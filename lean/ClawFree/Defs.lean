module
public import Std

/-! Core graph, claw-freeness, exact rational toughness, minimum-degree,
    BFS component-decomposition, and finite-list set helpers for the sharp
    minimum-degree theorem on minimally t-tough claw-free graphs (t >= 2). -/
@[expose] public section
namespace ClawFree

/-! ## Concrete `Fin n` graph and toughness definitions -/

abbrev Rel (n : Nat) := Fin n → Fin n → Prop

def Simple {n : Nat} (G : Rel n) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)

def Noncomplete {n : Nat} (G : Rel n) : Prop :=
  ∃ v w, v ≠ w ∧ ¬ G v w

def IsClawFree {n : Nat} (G : Rel n) : Prop :=
  ∀ v a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
    G v a → G v b → G v c → G a b ∨ G a c ∨ G b c

def deleteEdge {n : Nat} (G : Rel n) (x y : Fin n) : Rel n :=
  fun u v => G u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))

inductive Reach {n : Nat} (G : Rel n) (X : List (Fin n)) : Fin n → Fin n → Prop where
  | refl {u} : u ∉ X → Reach G X u u
  | step {u v w} : Reach G X u v → G v w → w ∉ X → Reach G X u w

inductive ReachIn {n : Nat} (G : Rel n) (R : List (Fin n)) : Fin n → Fin n → Prop where
  | refl {u} : u ∈ R → ReachIn G R u u
  | step {u v w} : ReachIn G R u v → G v w → w ∈ R → ReachIn G R u w

def Connected {n : Nat} (G : Rel n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, Reach G [] u v

def AtLeast {n : Nat} (G : Rel n) (X : List (Fin n)) (k : Nat) : Prop :=
  ∃ r : Fin k → Fin n, (∀ i, r i ∉ X) ∧
    (∀ i j, i ≠ j → ¬ Reach G X (r i) (r j))

def Tough {n : Nat} (G : Rel n) (p q : Nat) : Prop :=
  ∀ (X : List (Fin n)), X.Nodup → ∀ k, 2 ≤ k → AtLeast G X k →
    p * k ≤ q * X.length

def Attained {n : Nat} (G : Rel n) (p q : Nat) : Prop :=
  ∃ (X : List (Fin n)), X.Nodup ∧ ∃ k, 2 ≤ k ∧ AtLeast G X k ∧
    p * k = q * X.length

def MinimallyTough {n : Nat} (G : Rel n) (p q : Nat) : Prop :=
  Noncomplete G ∧ Tough G p q ∧ Attained G p q ∧
    ∀ x y, G x y → ¬ Tough (deleteEdge G x y) p q

noncomputable def Deg {n : Nat} (G : Rel n) (v : Fin n) : Nat :=
  letI : DecidablePred (G v) := fun w => Classical.propDecidable (G v w)
  ((List.finRange n).filter (fun w => decide (G v w))).length

noncomputable def minDeg {n : Nat} (G : Rel n) : Nat :=
  match (List.finRange n).map (Deg G) with
  | [] => 0
  | h :: t => t.foldl Nat.min h

/-! ## Elementary list helpers -/

section ListHelpers
variable {α β : Type}

theorem nodup_map_inj {xs : List α} {f : α → β}
    (hn : xs.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    exact hn.1 (hinj a b hfb.symm ▸ hb)

theorem nodup_get_eq {xs : List α} (hn : xs.Nodup) {i j : Fin xs.length}
    (h : xs.get i = xs.get j) : i = j := by
  apply Classical.byContradiction
  intro hne
  by_cases hlt : i.val < j.val
  · exact List.pairwise_iff_getElem.mp hn i.val j.val i.isLt j.isLt hlt h
  · have hgt : j.val < i.val := Classical.byContradiction (fun hge => hne (Fin.ext (by omega)))
    exact List.pairwise_iff_getElem.mp hn j.val i.val j.isLt i.isLt hgt h.symm

theorem filter_len_add {xs : List α} (p : α → Bool) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

theorem nodup_len_le_of_subset [DecidableEq α] {xs ys : List α}
    (hn : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    have ha : a ∈ ys := hsub a (by simp)
    have hrest : ∀ x ∈ l, x ∈ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (eq : x = a) => hn.1 (eq ▸ hx))).mpr (hsub x (by simp [hx]))
    have hih := ih hn.2 hrest
    have hl := List.length_erase_of_mem ha
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem nodup_len_eq_of_iff [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.length = ys.length :=
  Nat.le_antisymm
    (nodup_len_le_of_subset hx (fun a ha => (hiff a).mp ha))
    (nodup_len_le_of_subset hy (fun a ha => (hiff a).mpr ha))

theorem nodup_len_lt_of_ssubset [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) {b : α} (hb : b ∈ ys) (hbn : b ∉ xs) :
    xs.length < ys.length := by
  have hle := nodup_len_le_of_subset (List.nodup_cons.mpr ⟨hbn, hx⟩) (fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact hb
    · exact hsub a ha')
  simp only [List.length_cons] at hle; omega

theorem nodup_sub_eq_iff [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (_hy : ys.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys)
    (hlen : xs.length = ys.length) : ∀ a, a ∈ xs ↔ a ∈ ys := by
  intro a; constructor
  · exact hsub a
  · intro hay; apply Classical.byContradiction; intro han
    have := nodup_len_lt_of_ssubset hx hsub hay han; omega

theorem filter_compl_len [DecidableEq α] {univ xs : List α}
    (hu : univ.Nodup) (hx : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ univ) :
    (univ.filter (fun a => decide (a ∉ xs))).length + xs.length = univ.length := by
  have h1 := filter_len_add (xs := univ) (fun a => decide (a ∈ xs))
  have h2 : univ.filter (fun a => !decide (a ∈ xs)) = univ.filter (fun a => decide (a ∉ xs)) := by
    apply List.filter_congr; intro a _; by_cases ha : a ∈ xs <;> simp [ha]
  have h3 : (univ.filter (fun a => decide (a ∈ xs))).length = xs.length :=
    nodup_len_eq_of_iff (hu.filter _) hx (fun a => by simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩)
  rw [h2, h3] at h1; omega

theorem sum_map_le {xs : List α} (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sum_map_const {xs : List α} (c : Nat) :
    (xs.map (fun _ => c)).sum = c * xs.length := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.mul_succ]; omega

theorem sum_map_add {xs : List α} (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a r ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_filter_split {xs : List α} (p : α → Bool) (f : α → Nat) :
    (xs.map f).sum = ((xs.filter p).map f).sum + ((xs.filter (fun x => !p x)).map f).sum := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p a <;> simp <;> omega

theorem sum_map_perm_eq [DecidableEq α] (f : α → Nat) {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) :
    (xs.map f).sum = (ys.map f).sum := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b _ => exact False.elim (by simpa using (hiff b).mpr (by simp))
  | cons a r ih =>
    rw [List.nodup_cons] at hx
    have ha : a ∈ ys := (hiff a).mp (by simp)
    have hne_er : ∀ (l : List α) (p : α), l.Nodup → p ∈ l.erase a → p ≠ a := by
      intro l p hln; induction l with
      | nil => intro h; simp at h
      | cons b rb ihb =>
        rw [List.nodup_cons] at hln; intro hp
        by_cases hba : b = a
        · subst hba; simp at hp; intro e; exact hln.1 (e ▸ hp)
        · simp only [List.erase_cons, show (b == a) = false by simp [hba], Bool.false_eq_true,
            ↓reduceIte, List.mem_cons] at hp
          rcases hp with rfl | hr
          · exact hba
          · exact ihb hln.2 hr
    have hih := ih hx.2 (hy.erase a) (fun p => by
      constructor
      · intro hp; exact (List.mem_erase_of_ne (fun (e : p = a) => hx.1 (e ▸ hp))).mpr ((hiff p).mp (by simp [hp]))
      · intro hp
        exact (List.mem_cons.mp ((hiff p).mpr (List.mem_of_mem_erase hp))).resolve_left (hne_er ys p hy hp))
    have hsum_er : ∀ l : List α, a ∈ l → (l.map f).sum = f a + ((l.erase a).map f).sum := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons b rb ihb =>
        intro hm; by_cases hba : b = a
        · subst hba; simp
        · have hr := (List.mem_cons.mp hm).resolve_left (fun e => hba e.symm)
          have := ihb hr
          simp only [List.erase_cons, show (b == a) = false by simp [hba], Bool.false_eq_true,
            ↓reduceIte, List.map_cons, List.sum_cons, this]
          omega
    have hy_eq := hsum_er ys ha
    simp only [List.map_cons, List.sum_cons]; omega

theorem double_count_bip {β : Type} {L : List α} {R : List β} (adj : α → β → Bool) :
    (L.map (fun u => (R.filter (fun v => adj u v)).length)).sum =
    (R.map (fun v => (L.filter (fun u => adj u v)).length)).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
    rw [sum_map_const]; simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsplit : ∀ rs : List β,
        (rs.map (fun v => ((a :: rest).filter (fun u => adj u v)).length)).sum =
        (rs.filter (fun v => adj a v)).length + (rs.map (fun v => (rest.filter (fun u => adj u v)).length)).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons v r ihv =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihv, List.filter_cons, List.filter_cons]
        by_cases h : adj a v = true
        · simp [h]; omega
        · simp [h]; omega
    exact (hsplit R).symm

theorem foldl_min_ge {xs : List Nat} {init d : Nat}
    (hinit : d ≤ init) (hxs : ∀ x ∈ xs, d ≤ x) : d ≤ xs.foldl Nat.min init := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a r ih =>
    apply ih (Nat.le_min.mpr ⟨hinit, hxs a (by simp)⟩)
    intro x hx; exact hxs x (by simp [hx])

theorem foldl_min_le_init {xs : List Nat} {init : Nat} : xs.foldl Nat.min init ≤ init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons a r ih => exact Nat.le_trans ih (Nat.min_le_left _ _)

theorem foldl_min_le_mem {xs : List Nat} {init x : Nat} (hx : x ∈ xs) : xs.foldl Nat.min init ≤ x := by
  induction xs generalizing init with
  | nil => cases hx
  | cons a r ih =>
    rcases List.mem_cons.mp hx with rfl | hr
    · exact Nat.le_trans (foldl_min_le_init (xs := r) (init := Nat.min init x)) (Nat.min_le_right _ _)
    · exact ih hr

theorem foldl_min_mem {xs : List Nat} {init : Nat} :
    xs.foldl Nat.min init = init ∨ xs.foldl Nat.min init ∈ xs := by
  induction xs generalizing init with
  | nil => exact .inl rfl
  | cons a r ih =>
    rcases ih (init := Nat.min init a) with h | h
    · by_cases hle : init ≤ a
      · exact .inl (by rw [List.foldl_cons, h]; exact Nat.min_eq_left hle)
      · exact .inr (List.mem_cons.mpr (.inl (by rw [List.foldl_cons, h]; exact Nat.min_eq_right (by omega))))
    · exact .inr (List.mem_cons_of_mem _ h)

theorem exists_min_nat {P : Nat → Prop} (hex : ∃ m, P m) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  obtain ⟨m0, hm0⟩ := hex
  have haux : ∀ n, (∃ m, m ≤ n ∧ P m) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
    intro n; induction n with
    | zero =>
      rintro ⟨m, hle, hm⟩
      have : m = 0 := by omega
      subst this; exact ⟨0, hm, fun _ _ => Nat.zero_le _⟩
    | succ n ih =>
      rintro ⟨m, hle, hm⟩
      by_cases hprev : ∃ m', m' ≤ n ∧ P m'
      · exact ih hprev
      · refine ⟨n + 1, ?_, fun k hk => ?_⟩
        · have heq : m = n + 1 := Classical.byContradiction (fun hne => hprev ⟨m, by omega, hm⟩)
          exact heq ▸ hm
        · exact Classical.byContradiction (fun hlt => hprev ⟨k, by omega, hk⟩)
  exact haux m0 ⟨m0, Nat.le_refl _, hm0⟩

theorem exists_min_of_nonempty {xs : List α} (hne : xs ≠ []) (f : α → Nat) :
    ∃ x ∈ xs, ∀ y ∈ xs, f x ≤ f y := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a r ih =>
    cases r with
    | nil => exact ⟨a, by simp, fun y hy => by simp at hy; subst hy; exact Nat.le_refl _⟩
    | cons b t =>
      obtain ⟨x, hx, hmin⟩ := ih (by simp)
      by_cases hle : f a ≤ f x
      · exact ⟨a, by simp, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hmin y hy')⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · exact hmin y hy'⟩

end ListHelpers

/-! ## Minimum degree lemmas -/

theorem le_minDeg_of_forall {n : Nat} {G : Rel n} {d : Nat}
    (hn : 0 < n) (hall : ∀ v : Fin n, d ≤ Deg G v) : d ≤ minDeg G := by
  unfold minDeg
  cases h : (List.finRange n).map (Deg G) with
  | nil =>
    have hmem : Deg G ⟨0, hn⟩ ∈ (List.finRange n).map (Deg G) :=
      List.mem_map.mpr ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩
    rw [h] at hmem; simp at hmem
  | cons a t =>
    have hmem : ∀ x ∈ a :: t, d ≤ x := fun x hx => by
      rw [← h] at hx; rcases List.mem_map.mp hx with ⟨v, _, rfl⟩; exact hall v
    exact foldl_min_ge (hmem a (by simp)) (fun x hx => hmem x (by simp [hx]))

theorem minDeg_le_Deg {n : Nat} {G : Rel n} (v : Fin n) : minDeg G ≤ Deg G v := by
  unfold minDeg
  have hmem : Deg G v ∈ (List.finRange n).map (Deg G) :=
    List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
  cases h : (List.finRange n).map (Deg G) with
  | nil => rw [h] at hmem; simp at hmem
  | cons a t =>
    rw [h] at hmem
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact foldl_min_le_init
    · exact foldl_min_le_mem ht

theorem exists_eq_minDeg {n : Nat} {G : Rel n} (hn : 0 < n) :
    ∃ v : Fin n, Deg G v = minDeg G := by
  unfold minDeg
  cases h : (List.finRange n).map (Deg G) with
  | nil =>
    have hmem : Deg G ⟨0, hn⟩ ∈ (List.finRange n).map (Deg G) :=
      List.mem_map.mpr ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩
    rw [h] at hmem; simp at hmem
  | cons a t =>
    have hmem : t.foldl Nat.min a ∈ a :: t := by
      rcases foldl_min_mem (xs := t) (init := a) with h1 | h2
      · rw [h1]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h2
    rw [← h] at hmem
    rcases List.mem_map.mp hmem with ⟨v, _, hv⟩
    exact ⟨v, hv⟩

/-! ## Reachability and BFS component decomposition on `Fin n` -/

section ReachAndComps
variable {n : Nat}

theorem Reach.trans {G : Rel n} {X : List (Fin n)} {x y z : Fin n}
    (a : Reach G X x y) (b : Reach G X y z) : Reach G X x z := by
  induction b with
  | refl => exact a
  | step _ he hw ih => exact .step ih he hw

theorem Reach.live {G : Rel n} {X : List (Fin n)} {x y : Fin n}
    (a : Reach G X x y) : x ∉ X ∧ y ∉ X := by
  induction a with
  | refl h => exact ⟨h, h⟩
  | step _ _ hw ih => exact ⟨ih.1, hw⟩

theorem Reach.rev {G : Rel n} {X : List (Fin n)} {x y : Fin n}
    (hs : Simple G) (a : Reach G X x y) : Reach G X y x := by
  induction a with
  | refl h => exact .refl h
  | step b he hw ih => exact (Reach.step (.refl hw) (hs.2 _ _ he) (live b).2).trans ih

theorem Reach.mono_del {G : Rel n} {X Y : List (Fin n)} {x y : Fin n}
    (h : ∀ u, u ∉ X → u ∉ Y) (a : Reach G X x y) : Reach G Y x y := by
  induction a with
  | refl hu => exact .refl (h _ hu)
  | step _ he hw ih => exact .step ih he (h _ hw)

theorem Reach.mono_graph {G H : Rel n} {X : List (Fin n)} {x y : Fin n}
    (hsub : ∀ u v, G u v → H u v) (a : Reach G X x y) : Reach H X x y := by
  induction a with
  | refl hu => exact .refl hu
  | step _ he hw ih => exact .step ih (hsub _ _ he) hw

theorem AtLeast.mono_graph {G H : Rel n} {X : List (Fin n)} {k : Nat}
    (hsub : ∀ u v, G u v → H u v) (ha : AtLeast H X k) : AtLeast G X k := by
  obtain ⟨r, hr, hsep⟩ := ha
  exact ⟨r, hr, fun i j hij h => hsep i j hij (h.mono_graph hsub)⟩

theorem ReachIn.trans {G : Rel n} {R : List (Fin n)} {x y z : Fin n}
    (a : ReachIn G R x y) (b : ReachIn G R y z) : ReachIn G R x z := by
  induction b with
  | refl => exact a
  | step _ he hw ih => exact .step ih he hw

theorem ReachIn.live {G : Rel n} {R : List (Fin n)} {x y : Fin n}
    (a : ReachIn G R x y) : x ∈ R ∧ y ∈ R := by
  induction a with
  | refl h => exact ⟨h, h⟩
  | step _ _ hw ih => exact ⟨ih.1, hw⟩

theorem ReachIn.rev {G : Rel n} {R : List (Fin n)} {x y : Fin n}
    (hs : Simple G) (a : ReachIn G R x y) : ReachIn G R y x := by
  induction a with
  | refl h => exact .refl h
  | step b he hw ih => exact (ReachIn.step (.refl hw) (hs.2 _ _ he) (live b).2).trans ih

theorem ReachIn.of_reach {G : Rel n} {X R : List (Fin n)} {x y : Fin n}
    (h : ∀ u, u ∉ X → u ∈ R) (a : Reach G X x y) : ReachIn G R x y := by
  induction a with
  | refl hu => exact .refl (h _ hu)
  | step _ he hw ih => exact .step ih he (h _ hw)

theorem Reach.of_reachIn {G : Rel n} {X R : List (Fin n)} {x y : Fin n}
    (h : ∀ u, u ∈ R → u ∉ X) (a : ReachIn G R x y) : Reach G X x y := by
  induction a with
  | refl hu => exact .refl (h _ hu)
  | step _ he hw ih => exact .step ih he (h _ hw)

theorem connected_of_simple_tough {G : Rel n} {p q : Nat}
    (hn : 0 < n) (hs : Simple G) (hp : 0 < p) (ht : Tough G p q) : Connected G := by
  refine ⟨hn, fun u v => Classical.byContradiction (fun hnr => ?_)⟩
  have ha : AtLeast G [] 2 :=
    ⟨fun i => if i.val = 0 then u else v, fun _ => by simp, fun i j hij hr => by
      by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
        simp only [hi, hj, ↓reduceIte] at hr; exact hnr hr
      · have hj : j.val = 0 := by omega
        simp only [hi, hj, ↓reduceIte] at hr; exact hnr (hr.rev hs)⟩
  have hbd := ht [] .nil 2 (Nat.le_refl 2) ha
  simp at hbd; omega

/-- BFS component finder on a nodup vertex list `X : List (Fin n)`. -/
def bfsAux (adj : Fin n → Fin n → Bool) (X : List (Fin n)) :
    Nat → List (Fin n) → List (Fin n) → List (Fin n)
  | 0, visited, _ => visited
  | fuel + 1, visited, frontier =>
    let nxt := X.filter (fun w => decide (w ∉ visited) && frontier.any (fun v => adj v w))
    if nxt.isEmpty then visited else bfsAux adj X fuel (visited ++ nxt) nxt

def bfsComp (adj : Fin n → Fin n → Bool) (X : List (Fin n)) (u : Fin n) : List (Fin n) :=
  if u ∈ X then bfsAux adj X X.length [u] [u] else []

theorem bfsAux_closed {G : Rel n} {adj : Fin n → Fin n → Bool} {X : List (Fin n)}
    (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v) :
    ∀ fuel vis front,
      vis.Nodup → (∀ x ∈ vis, x ∈ X) → (∀ x ∈ front, x ∈ vis) →
      (∀ v ∈ vis, v ∉ front → ∀ w ∈ X, G v w → w ∈ vis) →
      X.length ≤ vis.length + fuel →
      ∀ v ∈ bfsAux adj X fuel vis front, ∀ w ∈ X, G v w → w ∈ bfsAux adj X fuel vis front
  | 0, vis, _, hn, hsub, _, _, hlen, _, _, w, hw, _ => by
    change w ∈ vis
    apply Classical.byContradiction; intro hwn
    have h2 := nodup_len_le_of_subset (List.nodup_cons.mpr ⟨hwn, hn⟩) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hw
      · exact hsub y hy')
    simp only [List.length_cons] at h2; omega
  | fuel + 1, vis, front, hn, hsub, hfv, hcl, hlen, v, hv, w, hw, hvw => by
    unfold bfsAux at hv ⊢
    dsimp only at hv ⊢
    by_cases he : (X.filter (fun w => decide (w ∉ vis) && front.any (fun u => adj u w))).isEmpty = true
    · simp only [he] at hv ⊢
      by_cases hvf : v ∈ front
      · apply Classical.byContradiction; intro hwn
        have hmem : w ∈ X.filter (fun w => decide (w ∉ vis) && front.any (fun u => adj u w)) :=
          List.mem_filter.mpr ⟨hw, by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hwn, List.any_eq_true.mpr ⟨v, hvf, (hadj v w).mpr hvw⟩⟩⟩
        rw [List.isEmpty_iff] at he; rw [he] at hmem; simp at hmem
      · exact hcl v hv hvf w hw hvw
    · simp only [he] at hv ⊢
      let nxt := X.filter (fun w => decide (w ∉ vis) && front.any (fun u => adj u w))
      have hpos : 0 < nxt.length := by
        cases hnx : nxt with
        | nil => exact False.elim (he (by rw [List.isEmpty_iff]; exact hnx))
        | cons _ _ => simp
      have hnd_app : (vis ++ nxt).Nodup := List.nodup_append.mpr ⟨hn, hXn.filter _, fun x hx y hy h => by
        subst h; have hp := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hy).2
        exact (decide_eq_true_eq.mp hp.1) hx⟩
      have hsub_app : ∀ x ∈ vis ++ nxt, x ∈ X := fun x hx =>
        (List.mem_append.mp hx).elim (hsub x) (fun h => (List.mem_filter.mp h).1)
      have hcl_app : ∀ a ∈ vis ++ nxt, a ∉ nxt → ∀ b ∈ X, G a b → b ∈ vis ++ nxt := by
        intro a ha han b hb hab
        have hav := (List.mem_append.mp ha).resolve_right han
        by_cases haf : a ∈ front
        · by_cases hbv : b ∈ vis
          · exact List.mem_append.mpr (.inl hbv)
          · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hb, by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨hbv, List.any_eq_true.mpr ⟨a, haf, (hadj a b).mpr hab⟩⟩⟩))
        · exact List.mem_append.mpr (.inl (hcl a hav haf b hb hab))
      have hlen' : X.length ≤ (vis ++ nxt).length + fuel := by simp only [List.length_append]; omega
      exact bfsAux_closed hXn hadj fuel (vis ++ nxt) nxt hnd_app hsub_app
        (fun x hx => List.mem_append.mpr (.inr hx)) hcl_app hlen' v hv w hw hvw

theorem bfsAux_mono {adj : Fin n → Fin n → Bool} {X : List (Fin n)} :
    ∀ fuel vis front x, x ∈ vis → x ∈ bfsAux adj X fuel vis front
  | 0, _, _, _, hx => hx
  | fuel + 1, vis, front, x, hx => by
    unfold bfsAux; dsimp only; split
    · exact hx
    · exact bfsAux_mono fuel _ _ x (List.mem_append.mpr (.inl hx))

theorem bfsAux_sound {G : Rel n} {adj : Fin n → Fin n → Bool} {X : List (Fin n)}
    (hadj : ∀ u v, adj u v = true ↔ G u v) (u : Fin n) :
    ∀ fuel vis front, (∀ x ∈ vis, ReachIn G X u x) → (∀ x ∈ front, ReachIn G X u x) →
      ∀ x ∈ bfsAux adj X fuel vis front, ReachIn G X u x
  | 0, _, _, hv, _, x, hx => hv x hx
  | fuel + 1, vis, front, hv, hf, x, hx => by
    unfold bfsAux at hx; dsimp only at hx; split at hx
    · exact hv x hx
    · have hnext : ∀ y ∈ X.filter (fun w => decide (w ∉ vis) && front.any (fun v => adj v w)),
          ReachIn G X u y := fun y hy => by
        have hm := List.mem_filter.mp hy
        have hp := (Bool.and_eq_true _ _).mp hm.2
        rcases List.any_eq_true.mp hp.2 with ⟨v, hvF, hvw⟩
        exact .step (hf v hvF) ((hadj v y).mp hvw) hm.1
      exact bfsAux_sound hadj u fuel _ _ (fun y hy => (List.mem_append.mp hy).elim (hv y) (hnext y)) hnext x hx

theorem bfsAux_nodup {adj : Fin n → Fin n → Bool} {X : List (Fin n)} (hXn : X.Nodup) :
    ∀ fuel vis front, vis.Nodup → (bfsAux adj X fuel vis front).Nodup
  | 0, _, _, hv => hv
  | fuel + 1, vis, front, hv => by
    unfold bfsAux; dsimp only; split
    · exact hv
    · apply bfsAux_nodup hXn
      exact List.nodup_append.mpr ⟨hv, hXn.filter _, fun x hx y hy h => by
        subst h; have hp := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hy).2
        exact (decide_eq_true_eq.mp hp.1) hx⟩

theorem mem_bfsComp_iff {G : Rel n} {adj : Fin n → Fin n → Bool} {X : List (Fin n)}
    (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v) {u w : Fin n} (hu : u ∈ X) :
    w ∈ bfsComp adj X u ↔ ReachIn G X u w := by
  unfold bfsComp; simp only [hu, ↓reduceIte]
  constructor
  · exact bfsAux_sound hadj u X.length [u] [u]
      (fun x hx => by have := List.mem_singleton.mp hx; subst x; exact .refl hu)
      (fun x hx => by have := List.mem_singleton.mp hx; subst x; exact .refl hu) w
  · intro hr; induction hr with
    | refl _ => exact bfsAux_mono X.length [u] [u] u (by simp)
    | step _ he hw ih =>
      exact bfsAux_closed hXn hadj X.length [u] [u] (by simp)
        (fun x hx => by have := List.mem_singleton.mp hx; subst x; exact hu)
        (fun x hx => hx) (fun x hx hxf => False.elim (hxf hx)) (by simp) _ ih _ hw he

def compsAux (adj : Fin n → Fin n → Bool) (X : List (Fin n)) :
    Nat → List (Fin n) → List (List (Fin n))
  | 0, _ => []
  | fuel + 1, rem =>
    match rem with
    | [] => []
    | u :: _ =>
      let C := bfsComp adj X u
      C :: compsAux adj X fuel (rem.filter (fun w => decide (w ∉ C)))

def allComps (adj : Fin n → Fin n → Bool) (X : List (Fin n)) : List (List (Fin n)) :=
  compsAux adj X X.length X

theorem compsAux_spec {G : Rel n} {adj : Fin n → Fin n → Bool} {X : List (Fin n)}
    (hs : Simple G) (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v) :
    ∀ fuel rem, rem.Nodup → (∀ x ∈ rem, x ∈ X) →
      (∀ u ∈ rem, ∀ w ∈ X, ReachIn G X u w → w ∈ rem) → rem.length ≤ fuel →
      let cs := compsAux adj X fuel rem
      (∀ C ∈ cs, C ≠ []) ∧ (∀ C ∈ cs, C.Nodup) ∧
      (∀ C ∈ cs, ∀ x ∈ C, x ∈ rem) ∧
      (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ C, ReachIn G X x y) ∧
      (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ X, G x y → y ∈ C) ∧
      (∀ x ∈ rem, ∃ C ∈ cs, x ∈ C) ∧
      cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) ∧
      (cs.map List.length).sum = rem.length
  | 0, [], _, _, _, _ => by simp [compsAux]
  | 0, _ :: _, _, _, _, hlen => by simp at hlen
  | fuel + 1, [], _, _, _, _ => by simp [compsAux]
  | fuel + 1, u :: rest, hrn, hrsub, hrcl, hlen => by
    change
      let C := bfsComp adj X u
      let cs := C :: compsAux adj X fuel ((u :: rest).filter (fun w => decide (w ∉ C)))
      _
    let C := bfsComp adj X u
    have huX : u ∈ X := hrsub u (by simp)
    have hiff : ∀ w, w ∈ C ↔ ReachIn G X u w := fun w => mem_bfsComp_iff hXn hadj huX
    have huC : u ∈ C := (hiff u).mpr (.refl huX)
    have hCne : C ≠ [] := List.ne_nil_of_mem huC
    have hCn : C.Nodup := by
      change (bfsComp adj X u).Nodup; unfold bfsComp; simp only [huX, ↓reduceIte]
      exact bfsAux_nodup hXn _ _ _ (by simp)
    have hC_rem : ∀ w ∈ C, w ∈ u :: rest := fun w hw =>
      have hr := (hiff w).mp hw; hrcl u (by simp) w hr.live.2 hr
    let rem' := (u :: rest).filter (fun w => decide (w ∉ C))
    have hrem'_n : rem'.Nodup := hrn.filter _
    have hrem'_sub : ∀ x ∈ rem', x ∈ X := fun x hx => hrsub x (List.mem_filter.mp hx).1
    have hrem'_cl : ∀ a ∈ rem', ∀ b ∈ X, ReachIn G X a b → b ∈ rem' := fun a ha b hb hab => by
      have hm := List.mem_filter.mp ha
      refine List.mem_filter.mpr ⟨hrcl a hm.1 b hb hab, decide_eq_true (fun hbC =>
        (decide_eq_true_eq.mp hm.2) ((hiff a).mpr (((hiff b).mp hbC).trans (hab.rev hs))))⟩
    have hsum_split : C.length + rem'.length = (u :: rest).length := by
      have h1 := filter_compl_len hrn hCn hC_rem
      change rem'.length + C.length = (u :: rest).length at h1
      omega
    have hCpos : 0 < C.length := List.length_pos_of_mem huC
    obtain ⟨hne, hnd, hsub', hcon, hclo, hcov, hpw, hsum⟩ :=
      compsAux_spec hs hXn hadj fuel rem' hrem'_n hrem'_sub hrem'_cl (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro D hD; rcases List.mem_cons.mp hD with rfl | hD'; exact hCne; exact hne D hD'
    · intro D hD; rcases List.mem_cons.mp hD with rfl | hD'; exact hCn; exact hnd D hD'
    · intro D hD x hx; rcases List.mem_cons.mp hD with rfl | hD'; exact hC_rem x hx; exact (List.mem_filter.mp (hsub' D hD' x hx)).1
    · intro D hD x hx y hy; rcases List.mem_cons.mp hD with rfl | hD'
      exact ((hiff x).mp hx).rev hs |>.trans ((hiff y).mp hy); exact hcon D hD' x hx y hy
    · intro D hD x hx y hy hxy; rcases List.mem_cons.mp hD with rfl | hD'
      exact (hiff y).mpr (.step ((hiff x).mp hx) hxy hy); exact hclo D hD' x hx y hy hxy
    · intro x hx; by_cases hxC : x ∈ C
      · exact ⟨C, List.mem_cons_self, hxC⟩
      · obtain ⟨D, hD, hxD⟩ := hcov x (List.mem_filter.mpr ⟨hx, decide_eq_true hxC⟩)
        exact ⟨D, List.mem_cons_of_mem _ hD, hxD⟩
    · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro D hD x hxC hxD
      exact (decide_eq_true_eq.mp (List.mem_filter.mp (hsub' D hD x hxD)).2) hxC
    · change C.length + ((compsAux adj X fuel rem').map List.length).sum = (u :: rest).length; omega

theorem allComps_spec {G : Rel n} {adj : Fin n → Fin n → Bool} {X : List (Fin n)}
    (hs : Simple G) (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v) :
    let cs := allComps adj X
    (∀ C ∈ cs, C ≠ []) ∧ (∀ C ∈ cs, C.Nodup) ∧
    (∀ C ∈ cs, ∀ x ∈ C, x ∈ X) ∧
    (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ C, ReachIn G X x y) ∧
    (∀ C ∈ cs, ∀ x ∈ C, ∀ y ∈ X, G x y → y ∈ C) ∧
    (∀ x ∈ X, ∃ C ∈ cs, x ∈ C) ∧
    cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) ∧
    (cs.map List.length).sum = X.length :=
  compsAux_spec hs hXn hadj X.length X hXn (fun _ h => h) (fun _ _ _ hw _ => hw) (Nat.le_refl _)

theorem pairwise_eq_of_mem {α : Type} {cs : List (List α)}
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂))
    {C₁ C₂ : List α} (h1 : C₁ ∈ cs) (h2 : C₂ ∈ cs) {x : α} (hx1 : x ∈ C₁) (hx2 : x ∈ C₂) :
    C₁ = C₂ :=
  Classical.byContradiction (fun hne => by
    obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp h1
    obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp h2
    by_cases hlt : i1.val < i2.val
    · exact List.pairwise_iff_getElem.mp hpw i1.val i2.val i1.isLt i2.isLt hlt x
        (by rw [show cs[i1.val]'i1.isLt = C₁ from hi1]; exact hx1)
        (by rw [show cs[i2.val]'i2.isLt = C₂ from hi2]; exact hx2)
    · have hgt : i2.val < i1.val := Classical.byContradiction (fun hge =>
        hne (by rw [← hi1, ← hi2]; exact congrArg cs.get (Fin.ext (by omega))))
      exact List.pairwise_iff_getElem.mp hpw i2.val i1.val i2.isLt i1.isLt hgt x
        (by rw [show cs[i2.val]'i2.isLt = C₂ from hi2]; exact hx2)
        (by rw [show cs[i1.val]'i1.isLt = C₁ from hi1]; exact hx1))

theorem atLeast_le_comps_exact {G : Rel n} {adj : Fin n → Fin n → Bool}
    {X S : List (Fin n)} {k : Nat}
    (hs : Simple G) (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v)
    (hSX : ∀ u, u ∉ S ↔ u ∈ X) (ha : AtLeast G S k) :
    k ≤ (allComps adj X).length := by
  obtain ⟨r, hr, hsep⟩ := ha
  obtain ⟨_, _, _, hcon, _, hcov, _, _⟩ := allComps_spec hs hXn hadj
  let cs := allComps adj X
  have hpick : ∀ i : Fin k, ∃ j : Fin cs.length, r i ∈ cs.get j := fun i => by
    obtain ⟨C, hC, hmem⟩ := hcov (r i) ((hSX _).mp (hr i))
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hC
    exact ⟨j, hj ▸ hmem⟩
  let f : Fin k → Fin cs.length := fun i => Classical.choose (hpick i)
  have hf : ∀ i, r i ∈ cs.get (f i) := fun i => Classical.choose_spec (hpick i)
  have hinj : ∀ i j, f i = f j → i = j := fun i j heq =>
    Classical.byContradiction (fun hne =>
      hsep i j hne (Reach.of_reachIn (fun u hu => (hSX u).mpr hu)
        (hcon _ (List.get_mem cs (f i)) _ (hf i) _ (heq ▸ hf j))))
  have hnd : ((List.finRange k).map f).Nodup := nodup_map_inj (List.nodup_finRange k) hinj
  have hle := nodup_len_le_of_subset hnd (fun x _ => List.mem_finRange x)
  simpa using hle

theorem atLeast_of_comps {G : Rel n} {adj : Fin n → Fin n → Bool}
    {X S : List (Fin n)}
    (hs : Simple G) (hXn : X.Nodup) (hadj : ∀ u v, adj u v = true ↔ G u v)
    (hSX : ∀ u, u ∉ S ↔ u ∈ X) :
    AtLeast G S (allComps adj X).length := by
  obtain ⟨hne, _, hsub, _, hclo, _, hpw, _⟩ := allComps_spec hs hXn hadj
  let cs := allComps adj X
  have hpick : ∀ i : Fin cs.length, ∃ v : Fin n, v ∈ cs.get i := fun i =>
    List.exists_mem_of_ne_nil _ (hne _ (List.get_mem cs i))
  refine ⟨fun i => Classical.choose (hpick i),
    fun i => (hSX _).mpr (hsub _ (List.get_mem cs i) _ (Classical.choose_spec (hpick i))),
    fun i j hij hrr => ?_⟩
  have hmem_C : ∀ {a b : Fin n} (C : List (Fin n)), C ∈ cs → ReachIn G X a b → a ∈ C → b ∈ C := by
    intro a b C hC hr; induction hr with
    | refl _ => exact id
    | step _ he hw ih => intro h; exact hclo C hC _ (ih h) _ hw he
  have hri := ReachIn.of_reach (fun u hu => (hSX u).mp hu) hrr
  have hbj := hmem_C (cs.get i) (List.get_mem cs i) hri (Classical.choose_spec (hpick i))
  have heqC := pairwise_eq_of_mem hpw (List.get_mem cs i) (List.get_mem cs j) hbj (Classical.choose_spec (hpick j))
  have hcs_nd : cs.Nodup :=
    hpw.imp_of_mem (fun {C₁ C₂} hC₁ _ hdisj heq => by
      subst heq; obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C₁ (hne C₁ hC₁); exact hdisj v hv hv)
  exact hij (nodup_get_eq hcs_nd heqC)

end ReachAndComps

/-! ## Classical canonical set operations on `List (Fin n)` -/

noncomputable section SetOps
variable {n : Nat}

def adjB (G : Rel n) (u v : Fin n) : Bool :=
  @decide (G u v) (Classical.propDecidable _)

theorem adjB_iff (G : Rel n) (u v : Fin n) : adjB G u v = true ↔ G u v := by
  unfold adjB; exact @decide_eq_true_iff (G u v) (Classical.propDecidable _)

def complL (S : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∉ S))

theorem complL_nodup (S : List (Fin n)) : (complL S).Nodup := (List.nodup_finRange n).filter _

theorem mem_complL_iff (S : List (Fin n)) (v : Fin n) : v ∈ complL S ↔ v ∉ S := by
  simp [complL, List.mem_finRange]

theorem complL_len {S : List (Fin n)} (hS : S.Nodup) : (complL S).length + S.length = n := by
  have := filter_compl_len (List.nodup_finRange n) hS (fun a _ => List.mem_finRange a)
  rwa [List.length_finRange] at this

def comps (G : Rel n) (S : List (Fin n)) : List (List (Fin n)) :=
  allComps (adjB G) (complL S)

def nbrs (G : Rel n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun w => adjB G v w)

theorem nbrs_nodup (G : Rel n) (v : Fin n) : (nbrs G v).Nodup := (List.nodup_finRange n).filter _

theorem mem_nbrs_iff (G : Rel n) (v w : Fin n) : w ∈ nbrs G v ↔ G v w := by
  simp [nbrs, List.mem_finRange, adjB_iff]

theorem deg_eq_nbrs_len (G : Rel n) (v : Fin n) : Deg G v = (nbrs G v).length := rfl

def cNbrs (G : Rel n) (v : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun w => decide (w = v) || adjB G v w)

theorem cNbrs_nodup (G : Rel n) (v : Fin n) : (cNbrs G v).Nodup := (List.nodup_finRange n).filter _

theorem mem_cNbrs_iff (G : Rel n) (v w : Fin n) : w ∈ cNbrs G v ↔ w = v ∨ G v w := by
  simp [cNbrs, List.mem_finRange, adjB_iff]

theorem cNbrs_len {G : Rel n} (hs : Simple G) (v : Fin n) : (cNbrs G v).length = Deg G v + 1 := by
  have hvn : v ∉ nbrs G v := fun h => hs.1 v ((mem_nbrs_iff G v v).mp h)
  have heq := nodup_len_eq_of_iff (cNbrs_nodup G v) (List.nodup_cons.mpr ⟨hvn, nbrs_nodup G v⟩)
    (fun w => by simp [mem_cNbrs_iff, mem_nbrs_iff])
  simpa [deg_eq_nbrs_len] using heq

def bdy (G : Rel n) (C : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun w => decide (w ∉ C) && C.any (fun v => adjB G v w))

theorem bdy_nodup (G : Rel n) (C : List (Fin n)) : (bdy G C).Nodup := (List.nodup_finRange n).filter _

theorem mem_bdy_iff (G : Rel n) (C : List (Fin n)) (w : Fin n) :
    w ∈ bdy G C ↔ w ∉ C ∧ ∃ v ∈ C, G v w := by
  simp [bdy, List.mem_finRange, adjB_iff]

def nbrsIn (G : Rel n) (v : Fin n) (U : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun w => decide (w ∈ U) && adjB G v w)

theorem nbrsIn_nodup (G : Rel n) (v : Fin n) (U : List (Fin n)) : (nbrsIn G v U).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_nbrsIn_iff (G : Rel n) (v : Fin n) (U : List (Fin n)) (w : Fin n) :
    w ∈ nbrsIn G v U ↔ w ∈ U ∧ G v w := by
  simp [nbrsIn, List.mem_finRange, adjB_iff]

def interL (A B : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun w => decide (w ∈ A ∧ w ∈ B))

theorem interL_nodup (A B : List (Fin n)) : (interL A B).Nodup := (List.nodup_finRange n).filter _

theorem mem_interL_iff (A B : List (Fin n)) (w : Fin n) : w ∈ interL A B ↔ w ∈ A ∧ w ∈ B := by
  simp [interL, List.mem_finRange]

def unionL (A B : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun w => decide (w ∈ A ∨ w ∈ B))

theorem unionL_nodup (A B : List (Fin n)) : (unionL A B).Nodup := (List.nodup_finRange n).filter _

theorem mem_unionL_iff (A B : List (Fin n)) (w : Fin n) : w ∈ unionL A B ↔ w ∈ A ∨ w ∈ B := by
  simp [unionL, List.mem_finRange]

def diffL (A B : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun w => decide (w ∈ A ∧ w ∉ B))

theorem diffL_nodup (A B : List (Fin n)) : (diffL A B).Nodup := (List.nodup_finRange n).filter _

theorem mem_diffL_iff (A B : List (Fin n)) (w : Fin n) : w ∈ diffL A B ↔ w ∈ A ∧ w ∉ B := by
  simp [diffL, List.mem_finRange]

theorem union_add_inter_len (A B : List (Fin n)) :
    (unionL A B).length + (interL A B).length = (diffL A []).length + (diffL B []).length := by
  have h1 := nodup_len_eq_of_iff (unionL_nodup A B)
    (List.nodup_append.mpr ⟨diffL_nodup A [], diffL_nodup B A, fun x hx y hy h => by
      subst h; exact ((mem_diffL_iff B A x).mp hy).2 ((mem_diffL_iff A [] x).mp hx).1⟩)
    (fun w => by simp only [mem_unionL_iff, mem_diffL_iff, List.mem_append, List.not_mem_nil, not_false_eq_true, and_true]; by_cases h : w ∈ A <;> simp [h])
  have h2 := nodup_len_eq_of_iff (diffL_nodup B [])
    (List.nodup_append.mpr ⟨diffL_nodup B A, interL_nodup A B, fun x hx y hy h => by
      subst h; exact ((mem_diffL_iff B A x).mp hx).2 ((mem_interL_iff A B x).mp hy).1⟩)
    (fun w => by simp [mem_diffL_iff, mem_interL_iff]; by_cases h : w ∈ A <;> simp [h])
  rw [List.length_append] at h1 h2; omega

theorem union_add_inter_nodup {A B : List (Fin n)} (hA : A.Nodup) (hB : B.Nodup) :
    (unionL A B).length + (interL A B).length = A.length + B.length := by
  have h1 := union_add_inter_len A B
  have hDA := nodup_len_eq_of_iff (diffL_nodup A []) hA (fun w => by simp [mem_diffL_iff])
  have hDB := nodup_len_eq_of_iff (diffL_nodup B []) hB (fun w => by simp [mem_diffL_iff])
  omega

theorem diff_add_inter_nodup {A B : List (Fin n)} (hA : A.Nodup) :
    (diffL A B).length + (interL A B).length = A.length := by
  have h := nodup_len_eq_of_iff hA
    (List.nodup_append.mpr ⟨diffL_nodup A B, interL_nodup A B, fun x hx y hy e => by
      subst e; exact ((mem_diffL_iff A B x).mp hx).2 ((mem_interL_iff A B x).mp hy).2⟩)
    (fun w => by simp [mem_diffL_iff, mem_interL_iff]; by_cases hw : w ∈ B <;> simp [hw])
  rw [List.length_append] at h; omega

theorem claw_two_of_three_sets {G : Rel n} (hcf : IsClawFree G)
    {s x y z : Fin n} (hsx : G s x) (hsy : G s y) (hsz : G s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G x y ∨ G x z ∨ G y z :=
  hcf s x y z hxy hxz hyz hsx hsy hsz

theorem claw_at_most_two_sets {G : Rel n} (hcf : IsClawFree G)
    (cs : List (List (Fin n)))
    (hpw : cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂))
    (hnoE : cs.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ G x y))
    (s : Fin n) :
    (cs.filter (fun C => C.any (fun v => adjB G s v))).length ≤ 2 := by
  apply Classical.byContradiction; intro hgt
  cases hf : cs.filter (fun C => C.any (fun v => adjB G s v)) with
  | nil => rw [hf] at hgt; simp at hgt
  | cons C1 r1 =>
    cases r1 with
    | nil => rw [hf] at hgt; simp at hgt
    | cons C2 r2 =>
      cases r2 with
      | nil => rw [hf] at hgt; simp at hgt
      | cons C3 _ =>
        have hpick : ∀ C ∈ cs.filter (fun C => C.any (fun v => adjB G s v)), ∃ v ∈ C, G s v := fun C hC => by
          rcases List.any_eq_true.mp (List.mem_filter.mp hC).2 with ⟨v, hv, had⟩
          exact ⟨v, hv, (adjB_iff G s v).mp had⟩
        obtain ⟨x1, hx1, hs1⟩ := hpick C1 (by rw [hf]; simp)
        obtain ⟨x2, hx2, hs2⟩ := hpick C2 (by rw [hf]; simp)
        obtain ⟨x3, hx3, hs3⟩ := hpick C3 (by rw [hf]; simp)
        have hpwf := hpw.filter (fun C => C.any (fun v => adjB G s v))
        have hnoEf := hnoE.filter (fun C => C.any (fun v => adjB G s v))
        rw [hf] at hpwf hnoEf
        have h12d : ∀ a ∈ C1, a ∉ C2 := (List.pairwise_cons.mp hpwf).1 C2 (by simp)
        have h13d : ∀ a ∈ C1, a ∉ C3 := (List.pairwise_cons.mp hpwf).1 C3 (by simp)
        have h23d : ∀ a ∈ C2, a ∉ C3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpwf).2).1 C3 (by simp)
        have h12e : ∀ a ∈ C1, ∀ b ∈ C2, ¬ G a b := (List.pairwise_cons.mp hnoEf).1 C2 (by simp)
        have h13e : ∀ a ∈ C1, ∀ b ∈ C3, ¬ G a b := (List.pairwise_cons.mp hnoEf).1 C3 (by simp)
        have h23e : ∀ a ∈ C2, ∀ b ∈ C3, ¬ G a b := (List.pairwise_cons.mp (List.pairwise_cons.mp hnoEf).2).1 C3 (by simp)
        rcases hcf s x1 x2 x3 (fun e => h12d x1 hx1 (e ▸ hx2))
            (fun e => h13d x1 hx1 (e ▸ hx3)) (fun e => h23d x2 hx2 (e ▸ hx3)) hs1 hs2 hs3 with h | h | h
        · exact h12e x1 hx1 x2 hx2 h
        · exact h13e x1 hx1 x3 hx3 h
        · exact h23e x2 hx2 x3 hx3 h

/-- Separation lemma: if `A` and `B` are nonempty disjoint sets with no edges between them,
    and `S` covers all vertices outside `A ∪ B` (or simply `bdy G A ⊆ S`), then `AtLeast G S 2`. -/
theorem atLeast_two_of_sep {G : Rel n} (hs : Simple G)
    {A S : List (Fin n)} {b : Fin n} (hAne : A ≠ []) (hb_out : b ∉ A) (hb_S : b ∉ S)
    (hdisj : ∀ a ∈ A, a ∉ S) (hbdy : ∀ v ∈ bdy G A, v ∈ S) :
    AtLeast G S 2 := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil A hAne
  have hno_reach : ¬ Reach G S a b := fun hrr => by
    have hstay : ∀ {x y : Fin n}, Reach G S x y → x ∈ A → y ∈ A := by
      intro x y hr; induction hr with
      | refl _ => exact id
      | @step v w _ he hw ih =>
        intro hxA; apply Classical.byContradiction; intro hwn
        exact hw (hbdy w ((mem_bdy_iff G A w).mpr ⟨hwn, v, ih hxA, he⟩))
    exact hb_out (hstay hrr ha)
  exact ⟨fun i => if i.val = 0 then a else b,
    fun i => by
      dsimp only
      by_cases h : i.val = 0
      · simp [h]; exact hdisj a ha
      · simp [h]; exact hb_S,
    fun i j hij hr => by
      by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
        simp only [hi, hj, ↓reduceIte] at hr; exact hno_reach hr
      · have hj : j.val = 0 := by omega
        simp only [hi, hj, ↓reduceIte] at hr; exact hno_reach (hr.rev hs)⟩

def IsCut (G : Rel n) (S : List (Fin n)) : Prop :=
  S.Nodup ∧ 2 ≤ (comps G S).length

def Marked (G : Rel n) (k : Nat) (v : Fin n) : Prop :=
  ∃ U : List (Fin n), IsCut G U ∧ U.length = k ∧ v ∈ U

/-- Sum of `|N_S(C)|` over pairwise-disjoint edge-separated sets `cs` equals sum over `s ∈ S`
    of the number of sets in `cs` adjacent to `s`. -/
theorem sum_bdy_in_eq_sum_deg_to {G : Rel n} (hs : Simple G) (cs : List (List (Fin n))) (S : List (Fin n)) :
    (cs.map (fun C => (S.filter (fun s => C.any (fun v => adjB G s v))).length)).sum =
    (S.map (fun s => (cs.filter (fun C => C.any (fun v => adjB G s v))).length)).sum := by
  let _ := hs
  exact double_count_bip (fun (C : List (Fin n)) (s : Fin n) => C.any (fun v => adjB G s v))

theorem bdy_sub_of_comp {G : Rel n} (hs : Simple G) {S C : List (Fin n)} (_hS : S.Nodup)
    (hC : C ∈ comps G S) : ∀ w ∈ bdy G C, w ∈ S := by
  obtain ⟨_, _, hsub, _, hclo, _, _, _⟩ := allComps_spec hs (complL_nodup S) (adjB_iff G)
  intro w hw
  obtain ⟨hwnC, v, hvC, hvw⟩ := (mem_bdy_iff G C w).mp hw
  apply Classical.byContradiction; intro hwnS
  exact hwnC (hclo C hC v hvC w ((mem_complL_iff S w).mpr hwnS) hvw)

theorem comp_no_edge_other {G : Rel n} (hs : Simple G) {S C1 C2 : List (Fin n)}
    (h1 : C1 ∈ comps G S) (h2 : C2 ∈ comps G S) (hdisj : ∀ x ∈ C1, x ∉ C2) :
    ∀ x ∈ C1, ∀ y ∈ C2, ¬ G x y := by
  obtain ⟨_, _, hsub, _, hclo, _, _, _⟩ := allComps_spec hs (complL_nodup S) (adjB_iff G)
  intro x hx y hy hxy
  exact hdisj y (hclo C1 h1 x hx y (hsub C2 h2 y hy) hxy) hy

theorem comps_pairwise_no_edge {G : Rel n} (hs : Simple G) {S : List (Fin n)} :
    (comps G S).Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ G x y) := by
  obtain ⟨_, _, _, _, _, _, hpw, _⟩ := allComps_spec hs (complL_nodup S) (adjB_iff G)
  exact hpw.imp_of_mem (fun {C₁ C₂} h1 h2 hd => comp_no_edge_other hs h1 h2 hd)

theorem bdy_len_eq_filter {G : Rel n} (hs : Simple G) {S C : List (Fin n)} (hS : S.Nodup)
    (hC : C ∈ comps G S) :
    (S.filter (fun s => C.any (fun v => adjB G s v))).length = (bdy G C).length := by
  obtain ⟨_, _, hsub, _, _, _, _, _⟩ := allComps_spec hs (complL_nodup S) (adjB_iff G)
  apply nodup_len_eq_of_iff (hS.filter _) (bdy_nodup G C)
  intro s; simp only [List.mem_filter, List.any_eq_true, adjB_iff, mem_bdy_iff]
  constructor
  · rintro ⟨hsS, v, hvC, hsv⟩
    exact ⟨fun hsC => ((mem_complL_iff S s).mp (hsub C hC s hsC)) hsS, v, hvC, hs.2 _ _ hsv⟩
  · rintro ⟨hsC, v, hvC, hvs⟩
    exact ⟨bdy_sub_of_comp hs hS hC s ((mem_bdy_iff G C s).mpr ⟨hsC, v, hvC, hvs⟩), v, hvC, hs.2 _ _ hvs⟩

theorem exists_min_cut {G : Rel n} (hs : Simple G) (hnc : Noncomplete G) :
    ∃ (k : Nat) (T : List (Fin n)), IsCut G T ∧ T.length = k ∧
      ∀ U : List (Fin n), IsCut G U → k ≤ U.length := by
  obtain ⟨a, b, hne, hna⟩ := hnc
  let S0 := (List.finRange n).filter (fun w => decide (w ≠ a ∧ w ≠ b))
  have hS0n : S0.Nodup := (List.nodup_finRange n).filter _
  have ha0 : a ∉ S0 := by simp [S0]
  have hb0 : b ∉ S0 := by simp [S0]
  have hno_ab : ¬ Reach G S0 a b := fun hr => by
    cases hr with
    | refl _ => exact hne rfl
    | @step v w _ hvw hw =>
      have hv_ab : v = a ∨ v = b := by
        have hvS := (‹Reach G S0 a v›).live.2
        have h' : ¬ v = a → v = b := by simpa [S0, List.mem_finRange] using hvS
        exact (Classical.em (v = a)).imp_right h'
      rcases hv_ab with rfl | rfl
      · exact hna hvw
      · exact hs.1 _ hvw
  have hcut0 : IsCut G S0 := ⟨hS0n, by
    have hA : AtLeast G S0 2 := ⟨fun i => if i.val = 0 then a else b,
      fun i => by by_cases h : i.val = 0 <;> simp [h, ha0, hb0],
      fun i j hij hr => by
        by_cases hi : i.val = 0
        · have hj : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
          simp only [hi, hj, ↓reduceIte] at hr; exact hno_ab hr
        · have hj : j.val = 0 := by omega
          simp only [hi, hj, ↓reduceIte] at hr; exact hno_ab (hr.rev hs)⟩
    exact atLeast_le_comps_exact hs (complL_nodup S0) (adjB_iff G) (fun u => (mem_complL_iff S0 u).symm) hA⟩
  have hmin : ∃ k, (∃ T : List (Fin n), IsCut G T ∧ T.length = k) ∧
      ∀ U : List (Fin n), IsCut G U → k ≤ U.length := by
    let P : Nat → Prop := fun m => ∃ T : List (Fin n), IsCut G T ∧ T.length = m
    obtain ⟨k, hk, hle⟩ := exists_min_nat (P := P) ⟨S0.length, S0, hcut0, rfl⟩
    exact ⟨k, hk, fun U hU => hle U.length ⟨U, hU, rfl⟩⟩
  obtain ⟨k, ⟨T, hT, hTl⟩, hle⟩ := hmin
  exact ⟨k, T, hT, hTl, hle⟩

theorem cut_bdy_ge_k {G : Rel n} (hs : Simple G) {k : Nat}
    (hmin : ∀ U : List (Fin n), IsCut G U → k ≤ U.length)
    {A : List (Fin n)} {b : Fin n} (hAne : A ≠ []) (hb_out : b ∉ A) (hb_bdy : b ∉ bdy G A) :
    k ≤ (bdy G A).length := by
  have hA2 := atLeast_two_of_sep hs hAne hb_out hb_bdy
    (fun a ha h => ((mem_bdy_iff G A a).mp h).1 ha) (fun _ h => h)
  have hcut : IsCut G (bdy G A) := ⟨bdy_nodup G A,
    atLeast_le_comps_exact hs (complL_nodup _) (adjB_iff G) (fun u => (mem_complL_iff _ u).symm) hA2⟩
  exact hmin (bdy G A) hcut

theorem comp_bdy_ge_k {G : Rel n} (hs : Simple G) {k : Nat}
    (hmin : ∀ U : List (Fin n), IsCut G U → k ≤ U.length)
    {S C : List (Fin n)} (hcut : IsCut G S) (hC : C ∈ comps G S) :
    k ≤ (bdy G C).length := by
  obtain ⟨hne, _, hsub, _, _, _, hpw, _⟩ := allComps_spec hs (complL_nodup S) (adjB_iff G)
  have hother : ∃ C' ∈ comps G S, C' ≠ C := by
    cases hf : comps G S with
    | nil => have := hcut.2; rw [hf] at this; simp at this
    | cons C1 r =>
      cases r with
      | nil => have := hcut.2; rw [hf] at this; simp at this
      | cons C2 t =>
        by_cases h1 : C1 = C
        · refine ⟨C2, by simp, fun h2 => ?_⟩
          have hnd : (comps G S).Nodup := hpw.imp_of_mem (fun {A B} hA _ hd e => by
            subst e; obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil A (hne A hA); exact hd v hv hv)
          rw [hf] at hnd
          exact (List.nodup_cons.mp hnd).1 (by simp [h2.trans h1.symm])
        · exact ⟨C1, by simp, h1⟩
  obtain ⟨C', hC', hneC⟩ := hother
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil C' (hne C' hC')
  have hdisj : ∀ x ∈ C, x ∉ C' := fun x hx hx' => hneC (pairwise_eq_of_mem hpw hC hC' hx hx').symm
  have hb_out : b ∉ C := fun h => hdisj b h hb
  have hb_S : b ∉ S := (mem_complL_iff S b).mp (hsub C' hC' b hb)
  have hb_bdy : b ∉ bdy G C := fun h => hb_S (bdy_sub_of_comp hs hcut.1 hC b h)
  exact cut_bdy_ge_k hs hmin (hne C hC) hb_out hb_bdy

theorem matthews_sumner {G : Rel n} (hs : Simple G) (hcf : IsClawFree G) {k : Nat}
    (hmin : ∀ U : List (Fin n), IsCut G U → k ≤ U.length)
    {S : List (Fin n)} (hcut : IsCut G S) :
    k * (comps G S).length ≤ 2 * S.length := by
  let cs := comps G S
  obtain ⟨_, _, _, _, _, _, hpw, _⟩ := allComps_spec hs (complL_nodup S) (adjB_iff G)
  have h1 : k * cs.length ≤ (cs.map (fun C => (S.filter (fun s => C.any (fun v => adjB G s v))).length)).sum := by
    calc k * cs.length
        = (cs.map (fun _ => k)).sum := (sum_map_const k).symm
      _ ≤ (cs.map (fun C => (bdy G C).length)).sum := sum_map_le _ _ (fun C hC => comp_bdy_ge_k hs hmin hcut hC)
      _ = (cs.map (fun C => (S.filter (fun s => C.any (fun v => adjB G s v))).length)).sum := by
          apply congrArg List.sum; apply List.map_congr_left; intro C hC
          exact (bdy_len_eq_filter hs hcut.1 hC).symm
  have h2 := sum_bdy_in_eq_sum_deg_to hs cs S
  have h3 : (S.map (fun s => (cs.filter (fun C => C.any (fun v => adjB G s v))).length)).sum ≤ 2 * S.length := by
    calc _ ≤ (S.map (fun _ => 2)).sum := sum_map_le _ _ (fun s _ => claw_at_most_two_sets hcf cs hpw (comps_pairwise_no_edge hs) s)
      _ = 2 * S.length := sum_map_const 2
  change k * cs.length ≤ 2 * S.length
  omega

end SetOps

end ClawFree
