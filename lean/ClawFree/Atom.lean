module
public import ClawFree.Defs

/-! Minimum-cut parameters, Matthews-Sumner consequence `k = 2t >= 4`,
    smallest component `A` of a minimum cut, and Lemma 2.1 (Atom Property). -/
@[expose] public section
namespace ClawFree

noncomputable section AtomSection
variable {n : Nat}

/-- Exact integer equality between `ceil(3*(p/q)) - 2` and `k + (k-1)/2 - 1`
    when `k * q = 2 * p`, `0 < q`, and `2 * q <= p`. -/
theorem ceil3t_eq {p q k : Nat} (hq : 0 < q) (hge2 : 2 * q ≤ p) (hk : k * q = 2 * p) :
    (3 * p + q - 1) / q - 2 = k + (k - 1) / 2 - 1 := by
  have hk4 : 4 ≤ k := by
    have : 4 * q ≤ k * q := by omega
    exact Nat.le_of_mul_le_mul_right this hq
  have hdiv : (3 * p + q - 1) / q = (3 * k + 1) / 2 := by
    by_cases hpar : k % 2 = 0
    · let m := k / 2
      have hkm : k = 2 * m := by omega
      have hpm : p = m * q := by
        have : 2 * (m * q) = 2 * p := by rw [← Nat.mul_assoc, ← hkm, hk]
        omega
      have h3m : (3 * m) * q = 3 * p := by rw [hpm, Nat.mul_assoc]
      have hlo : (3 * m) * q ≤ 3 * p + q - 1 := by omega
      have hhi : 3 * p + q - 1 < (3 * m + 1) * q := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h1 : (3 * p + q - 1) / q = 3 * m := Nat.div_eq_of_lt_le hlo hhi
      have h2 : (3 * k + 1) / 2 = 3 * m := by omega
      rw [h1, h2]
    · let m := k / 2
      have hkm : k = 2 * m + 1 := by omega
      have h2p : 2 * p = (2 * m + 1) * q := by rw [← hk, hkm]
      have h6p : 6 * p = (6 * m + 3) * q := by
        have h1 : 3 * (2 * p) = 3 * ((2 * m + 1) * q) := congrArg (3 * ·) h2p
        rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h1
        rw [show 3 * 2 = 6 from rfl, show 3 * (2 * m + 1) = 6 * m + 3 by omega] at h1
        exact h1
      have hlo : (3 * m + 2) * q ≤ 3 * p + q - 1 := by
        have h2l : 2 * ((3 * m + 2) * q) = (6 * m + 4) * q := by
          rw [← Nat.mul_assoc, show 2 * (3 * m + 2) = 6 * m + 4 by omega]
        have h2r : 2 * (3 * p + q - 1) = 6 * p + 2 * q - 2 := by omega
        have hsum : (6 * m + 4) * q + q = (6 * m + 3) * q + 2 * q := by
          rw [show 6 * m + 4 = (6 * m + 3) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.two_mul]; omega
        omega
      have hhi : 3 * p + q - 1 < (3 * m + 3) * q := by
        have h2r : 2 * ((3 * m + 3) * q) = (6 * m + 6) * q := by
          rw [← Nat.mul_assoc, show 2 * (3 * m + 3) = 6 * m + 6 by omega]
        have hsum : (6 * m + 6) * q = (6 * m + 3) * q + 3 * q := by
          rw [show 6 * m + 6 = (6 * m + 3) + 3 by omega, Nat.add_mul]
        omega
      have h1 : (3 * p + q - 1) / q = 3 * m + 2 := Nat.div_eq_of_lt_le hlo hhi
      have h2 : (3 * k + 1) / 2 = 3 * m + 2 := by omega
      rw [h1, h2]
  rw [hdiv]; omega

theorem min_cut_eq_2t {G : Rel n} (hs : Simple G) (_hnc : Noncomplete G) (hcf : IsClawFree G)
    {p q k : Nat} (hq : 0 < q) (hge2 : 2 * q ≤ p)
    (ht : Tough G p q) (hat : Attained G p q)
    (hT : ∃ T : List (Fin n), IsCut G T ∧ T.length = k)
    (hmin : ∀ U : List (Fin n), IsCut G U → k ≤ U.length) :
    4 ≤ k ∧ k * q = 2 * p := by
  obtain ⟨T, hTcut, hTlen⟩ := hT
  have hp_pos : 0 < p := by omega
  have hk_pos : 0 < k := by
    apply Classical.byContradiction; intro hk0
    have hke : k = 0 := by omega
    rw [hke] at hTlen
    have hbd := ht T hTcut.1 (comps G T).length hTcut.2
      (atLeast_of_comps hs (complL_nodup T) (adjB_iff G) (fun u => (mem_complL_iff T u).symm))
    rw [hTlen] at hbd; simp at hbd
    have hmul : 2 * p ≤ p * (comps G T).length := by
      rw [Nat.mul_comm 2 p]; exact Nat.mul_le_mul_left p hTcut.2
    omega
  -- Upper bound: k * q <= 2 * p from attained cut
  have hle : k * q ≤ 2 * p := by
    obtain ⟨X, hXn, c, hc2, ha, heq⟩ := hat
    have hc_le := atLeast_le_comps_exact hs (complL_nodup X) (adjB_iff G)
      (fun u => (mem_complL_iff X u).symm) ha
    have hms := matthews_sumner hs hcf hmin ⟨hXn, Nat.le_trans hc2 hc_le⟩
    have hkc : k * c ≤ 2 * X.length := Nat.le_trans (Nat.mul_le_mul_left k hc_le) hms
    have hmul : k * q * c ≤ 2 * p * c := by
      calc k * q * c = q * (k * c) := by rw [Nat.mul_comm k q, Nat.mul_assoc]
        _ ≤ q * (2 * X.length) := Nat.mul_le_mul_left q hkc
        _ = 2 * (q * X.length) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
        _ = 2 * (p * c) := by rw [← heq]
        _ = 2 * p * c := (Nat.mul_assoc 2 p c).symm
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- Lower bound: 2 * p <= k * q from min cut T (has exactly 2 components)
  have hge : 2 * p ≤ k * q := by
    have hms := matthews_sumner hs hcf hmin hTcut
    rw [hTlen] at hms
    have hc_eq2 : (comps G T).length = 2 := by
      have : k * (comps G T).length ≤ k * 2 := by omega
      have hle2 := Nat.le_of_mul_le_mul_left this hk_pos
      have := hTcut.2; omega
    have hbd := ht T hTcut.1 2 (Nat.le_refl 2)
      (hc_eq2 ▸ atLeast_of_comps hs (complL_nodup T) (adjB_iff G) (fun u => (mem_complL_iff T u).symm))
    rw [hTlen] at hbd
    have h1 : p * 2 ≤ q * k := hbd
    rw [Nat.mul_comm p 2, Nat.mul_comm q k] at h1
    exact h1
  have heq : k * q = 2 * p := Nat.le_antisymm hle hge
  have hk4 : 4 ≤ k := by
    have : 4 * q ≤ k * q := by omega
    exact Nat.le_of_mul_le_mul_right this hq
  exact ⟨hk4, heq⟩

theorem tough_k2_of_pq {G : Rel n} {p q k : Nat} (hq : 0 < q) (hk : k * q = 2 * p) :
    (Tough G p q ↔ Tough G k 2) := by
  constructor
  · intro ht X hXn c hc2 ha
    have hbd := ht X hXn c hc2 ha
    have : k * q * c ≤ 2 * q * X.length := by
      calc k * q * c = 2 * (p * c) := by rw [hk, Nat.mul_assoc]
        _ ≤ 2 * (q * X.length) := Nat.mul_le_mul_left 2 hbd
        _ = 2 * q * X.length := (Nat.mul_assoc 2 q X.length).symm
    have : q * (k * c) ≤ q * (2 * X.length) := by
      have h1 : k * q * c = q * (k * c) := by rw [Nat.mul_comm k q, Nat.mul_assoc]
      have h2 : 2 * q * X.length = q * (2 * X.length) := by rw [Nat.mul_comm 2 q, Nat.mul_assoc]
      omega
    exact Nat.le_of_mul_le_mul_left this hq
  · intro ht X hXn c hc2 ha
    have hbd := ht X hXn c hc2 ha
    have : 2 * (p * c) ≤ 2 * (q * X.length) := by
      calc 2 * (p * c) = k * q * c := by rw [hk, Nat.mul_assoc]
        _ = q * (k * c) := by rw [Nat.mul_comm k q, Nat.mul_assoc]
        _ ≤ q * (2 * X.length) := Nat.mul_le_mul_left q hbd
        _ = 2 * (q * X.length) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    omega

theorem minDeg_ge_k {G : Rel n} (hs : Simple G) {k : Nat}
    (hT : ∃ T : List (Fin n), IsCut G T ∧ T.length = k)
    (hmin : ∀ U : List (Fin n), IsCut G U → k ≤ U.length) :
    k ≤ minDeg G := by
  obtain ⟨T, hTcut, hTlen⟩ := hT
  obtain ⟨hne, _, _, _, _, _, hpw, hsum⟩ := allComps_spec hs (complL_nodup T) (adjB_iff G)
  have hcomp_ge2 : 2 ≤ (complL T).length := by
    cases hf : comps G T with
    | nil => have := hTcut.2; rw [hf] at this; simp at this
    | cons C1 r =>
      cases r with
      | nil => have := hTcut.2; rw [hf] at this; simp at this
      | cons C2 t =>
        change ∀ C ∈ comps G T, C ≠ [] at hne
        change ((comps G T).map List.length).sum = (complL T).length at hsum
        have h1 := List.length_pos_of_mem (List.exists_mem_of_ne_nil C1 (hne C1 (by rw [hf]; simp))).choose_spec
        have h2 := List.length_pos_of_mem (List.exists_mem_of_ne_nil C2 (hne C2 (by rw [hf]; simp))).choose_spec
        rw [hf] at hsum; simp at hsum; omega
  have hn_ge : k + 2 ≤ n := by have := complL_len hTcut.1; omega
  apply le_minDeg_of_forall (by omega)
  intro v
  rw [deg_eq_nbrs_len]
  by_cases hall : ∀ w : Fin n, w ≠ v → G v w
  · have hle := nodup_len_le_of_subset (ys := nbrs G v) ((List.nodup_finRange n).erase v)
      (fun w hw => (mem_nbrs_iff G v w).mpr (hall w (fun e => by subst e; exact List.Nodup.not_mem_erase (List.nodup_finRange n) hw)))
    rw [List.length_erase_of_mem (List.mem_finRange v), List.length_finRange] at hle; omega
  · have hex : ∃ w : Fin n, w ≠ v ∧ ¬ G v w := Classical.byContradiction (fun hno =>
      hall (fun w hne' => Classical.byContradiction (fun hna => hno ⟨w, hne', hna⟩)))
    obtain ⟨w, hne', hna⟩ := hex
    have hbd := cut_bdy_ge_k hs hmin (A := [v]) (b := w) (by simp) (by simp [hne'])
      (fun h => by obtain ⟨_, x, hx, hxw⟩ := (mem_bdy_iff G [v] w).mp h; simp at hx; subst hx; exact hna hxw)
    have heq := nodup_len_eq_of_iff (bdy_nodup G [v]) (nbrs_nodup G v) (fun x => by
      simp only [mem_bdy_iff, List.mem_singleton, exists_eq_left, mem_nbrs_iff]
      exact ⟨fun h => h.2, fun h => ⟨fun e => hs.1 v (e ▸ h), h⟩⟩)
    omega

theorem min_cut_two_comps {G : Rel n} (hs : Simple G) (hcf : IsClawFree G) {k : Nat} (hk : 1 ≤ k)
    (hmin : ∀ U : List (Fin n), IsCut G U → k ≤ U.length)
    {S : List (Fin n)} (hcut : IsCut G S) (hlen : S.length = k) :
    ∃ A B : List (Fin n),
      A ∈ comps G S ∧ B ∈ comps G S ∧ A ≠ B ∧
      (∀ C ∈ comps G S, C = A ∨ C = B) ∧
      (∀ x ∈ A, x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ G x y) ∧
      (∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ S) ∧
      (∀ s, s ∈ bdy G A ↔ s ∈ S) ∧
      (∀ s, s ∈ bdy G B ↔ s ∈ S) := by
  have hms := matthews_sumner hs hcf hmin hcut
  rw [hlen] at hms
  have hc2 : (comps G S).length = 2 := by
    have : k * (comps G S).length ≤ k * 2 := by omega
    have hle := Nat.le_of_mul_le_mul_left this (by omega)
    have := hcut.2; omega
  cases hf : comps G S with
  | nil => rw [hf] at hc2; simp at hc2
  | cons A r =>
    cases r with
    | nil => rw [hf] at hc2; simp at hc2
    | cons B t =>
      cases t with
      | cons _ _ => rw [hf] at hc2; simp at hc2
      | nil =>
        obtain ⟨hne, _, hsub, _, _, hcov, hpw, _⟩ := allComps_spec hs (complL_nodup S) (adjB_iff G)
        change ∀ C ∈ comps G S, C ≠ [] at hne
        change (comps G S).Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) at hpw
        change ∀ x ∈ complL S, ∃ C ∈ comps G S, x ∈ C at hcov
        rw [hf] at hpw
        have hdisj : ∀ x ∈ A, x ∉ B := (List.pairwise_cons.mp hpw).1 B (by simp)
        have hneAB : A ≠ B := fun e => by
          subst e; obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil A (hne A (by rw [hf]; simp)); exact hdisj v hv hv
        have hbdyA : ∀ s, s ∈ bdy G A ↔ s ∈ S := nodup_sub_eq_iff (bdy_nodup G A) hcut.1
          (bdy_sub_of_comp hs hcut.1 (by rw [hf]; simp))
          (Nat.le_antisymm (nodup_len_le_of_subset (bdy_nodup G A) (bdy_sub_of_comp hs hcut.1 (by rw [hf]; simp)))
            (hlen ▸ comp_bdy_ge_k hs hmin hcut (by rw [hf]; simp)))
        have hbdyB : ∀ s, s ∈ bdy G B ↔ s ∈ S := nodup_sub_eq_iff (bdy_nodup G B) hcut.1
          (bdy_sub_of_comp hs hcut.1 (by rw [hf]; simp))
          (Nat.le_antisymm (nodup_len_le_of_subset (bdy_nodup G B) (bdy_sub_of_comp hs hcut.1 (by rw [hf]; simp)))
            (hlen ▸ comp_bdy_ge_k hs hmin hcut (by rw [hf]; simp)))
        refine ⟨A, B, by simp, by simp, hneAB,
          fun C hC => by simpa using hC,
          hdisj,
          comp_no_edge_other hs (by rw [hf]; simp) (by rw [hf]; simp) hdisj,
          fun x => by
            by_cases hx : x ∈ S
            · exact .inr (.inr hx)
            · obtain ⟨C, hC, hxC⟩ := hcov x ((mem_complL_iff S x).mpr hx)
              rw [hf] at hC; rcases List.mem_cons.mp hC with rfl | hC'
              · exact .inl hxC
              · exact .inr (.inl ((List.mem_singleton.mp hC') ▸ hxC)),
          hbdyA, hbdyB⟩

/-- Atom bundle: a smallest component `A` across all cuts of size `k`. -/
structure AtomCtx (G : Rel n) (k : Nat) where
  T : List (Fin n)
  A : List (Fin n)
  B : List (Fin n)
  hTcut : IsCut G T
  hTlen : T.length = k
  hAmem : A ∈ comps G T
  hBmem : B ∈ comps G T
  hAn : A.Nodup
  hBn : B.Nodup
  hAne : A ≠ []
  hBne : B ≠ []
  hAB_len : A.length ≤ B.length
  hAB_disj : ∀ x ∈ A, x ∉ B
  hAT_disj : ∀ x ∈ A, x ∉ T
  hBT_disj : ∀ x ∈ B, x ∉ T
  hAB_noE : ∀ x ∈ A, ∀ y ∈ B, ¬ G x y
  hcov : ∀ x : Fin n, x ∈ A ∨ x ∈ B ∨ x ∈ T
  hbdyA : ∀ s, s ∈ bdy G A ↔ s ∈ T
  hbdyB : ∀ s, s ∈ bdy G B ↔ s ∈ T
  hA_min : ∀ U : List (Fin n), IsCut G U → U.length = k → ∀ C ∈ comps G U, A.length ≤ C.length

theorem exists_atom {G : Rel n} (hs : Simple G) (hcf : IsClawFree G) {k : Nat} (hk : 1 ≤ k)
    (hT0 : ∃ T : List (Fin n), IsCut G T ∧ T.length = k)
    (hmin : ∀ U : List (Fin n), IsCut G U → k ≤ U.length) :
    Nonempty (AtomCtx G k) := by
  let P : Nat → Prop := fun m => ∃ T : List (Fin n), IsCut G T ∧ T.length = k ∧ ∃ C ∈ comps G T, C.length = m
  have hex : ∃ m, P m := by
    obtain ⟨T0, hT0c, hT0l⟩ := hT0
    obtain ⟨A0, _, hA0m, _, _⟩ := min_cut_two_comps hs hcf hk hmin hT0c hT0l
    exact ⟨A0.length, T0, hT0c, hT0l, A0, hA0m, rfl⟩
  obtain ⟨m, ⟨T, hTcut, hTlen, A, hAmem, hAlen⟩, hm_min⟩ := exists_min_nat (P := P) hex
  have hAmin : ∀ U : List (Fin n), IsCut G U → U.length = k → ∀ C ∈ comps G U, A.length ≤ C.length :=
    fun U hUc hUl C hCm => hAlen ▸ hm_min C.length ⟨U, hUc, hUl, C, hCm, rfl⟩
  obtain ⟨C1, C2, h1m, h2m, _, honly, hd12, hno12, hcov, hb1, hb2⟩ :=
    min_cut_two_comps hs hcf hk hmin hTcut hTlen
  obtain ⟨hne, hnd, hsub, _, _, _, _, _⟩ := allComps_spec hs (complL_nodup T) (adjB_iff G)
  have hpickB : ∃ B : List (Fin n), B ∈ comps G T ∧ (∀ x ∈ A, x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ B, ¬ G x y) ∧ (∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ T) ∧ (∀ s, s ∈ bdy G B ↔ s ∈ T) := by
    rcases honly A hAmem with rfl | rfl
    · exact ⟨C2, h2m, hd12, hno12, hcov, hb2⟩
    · exact ⟨C1, h1m, fun x hx hy => hd12 x hy hx, fun x hx y hy h => hno12 y hy x hx (hs.2 _ _ h),
        fun x => (hcov x).elim (.inr ∘ .inl) (fun h => h.elim .inl (.inr ∘ .inr)), hb1⟩
  obtain ⟨B, hBmem, hdisjAB, hnoAB, hcovAB, hbdyB⟩ := hpickB
  have hbdyA : ∀ s, s ∈ bdy G A ↔ s ∈ T := by
    rcases honly A hAmem with rfl | rfl; exact hb1; exact hb2
  exact ⟨{
    T := T, A := A, B := B
    hTcut := hTcut, hTlen := hTlen, hAmem := hAmem, hBmem := hBmem
    hAn := hnd A hAmem, hBn := hnd B hBmem
    hAne := hne A hAmem, hBne := hne B hBmem
    hAB_len := hAmin T hTcut hTlen B hBmem
    hAB_disj := hdisjAB
    hAT_disj := fun x hx => (mem_complL_iff T x).mp (hsub A hAmem x hx)
    hBT_disj := fun x hx => (mem_complL_iff T x).mp (hsub B hBmem x hx)
    hAB_noE := hnoAB
    hcov := hcovAB
    hbdyA := hbdyA, hbdyB := hbdyB
    hA_min := hAmin }⟩

theorem atom_size_ge {G : Rel n} (hs : Simple G) {k p0 : Nat} (at_ : AtomCtx G k)
    (hδ : k + p0 ≤ minDeg G) : p0 + 1 ≤ at_.A.length := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil at_.A at_.hAne
  have hsub : ∀ w ∈ cNbrs G x, w ∈ at_.A ++ at_.T := fun w hw => by
    rcases (mem_cNbrs_iff G x w).mp hw with rfl | hxw
    · exact List.mem_append.mpr (.inl hx)
    · rcases at_.hcov w with hA | hB | hT
      · exact List.mem_append.mpr (.inl hA)
      · exact False.elim (at_.hAB_noE x hx w hB hxw)
      · exact List.mem_append.mpr (.inr hT)
  have hle := nodup_len_le_of_subset (cNbrs_nodup G x) hsub
  rw [List.length_append, at_.hTlen, cNbrs_len hs x] at hle
  have := minDeg_le_Deg (G := G) x
  omega

theorem atom_T_nbrs_clique {G : Rel n} (hs : Simple G) (hcf : IsClawFree G) {k : Nat}
    (at_ : AtomCtx G k) {s : Fin n} (hsT : s ∈ at_.T) :
    ∀ x ∈ nbrsIn G s at_.A, ∀ y ∈ nbrsIn G s at_.A, x ≠ y → G x y := by
  obtain ⟨_, b, hbB, hbs⟩ := (mem_bdy_iff G at_.B s).mp ((at_.hbdyB s).mpr hsT)
  intro x hx y hy hxy
  obtain ⟨hxA, hsx⟩ := (mem_nbrsIn_iff G s at_.A x).mp hx
  obtain ⟨hyA, hsy⟩ := (mem_nbrsIn_iff G s at_.A y).mp hy
  have hbx : b ≠ x := fun e => at_.hAB_disj x hxA (e ▸ hbB)
  have hby : b ≠ y := fun e => at_.hAB_disj y hyA (e ▸ hbB)
  rcases hcf s x y b hxy hbx.symm hby.symm hsx hsy (hs.2 _ _ hbs) with h | h | h
  · exact h
  · exact False.elim (at_.hAB_noE x hxA b hbB h)
  · exact False.elim (at_.hAB_noE y hyA b hbB h)

theorem atom_T_nbrs_ge2 {G : Rel n} (hs : Simple G) {k p0 : Nat} (hp1 : 1 ≤ p0)
    (at_ : AtomCtx G k) (_hδ : k + p0 ≤ minDeg G) (ha : p0 + 1 ≤ at_.A.length)
    {s : Fin n} (hsT : s ∈ at_.T) :
    2 ≤ (nbrsIn G s at_.A).length := by
  obtain ⟨_, x, hxA, hxs⟩ := (mem_bdy_iff G at_.A s).mp ((at_.hbdyA s).mpr hsT)
  have hpos : 1 ≤ (nbrsIn G s at_.A).length :=
    List.length_pos_of_mem ((mem_nbrsIn_iff G s at_.A x).mpr ⟨hxA, hs.2 _ _ hxs⟩)
  apply Classical.byContradiction; intro hlt
  have huniq : ∀ y ∈ at_.A, G s y → y = x := fun y hy hsy =>
    Classical.byContradiction (fun hne => by
      have hle := nodup_len_le_of_subset (ys := nbrsIn G s at_.A)
        (by simp [Ne.symm hne] : ([x, y] : List (Fin n)).Nodup)
        (fun z hz => by
          rcases List.mem_cons.mp hz with hz1 | hz'
          · rw [hz1]; exact (mem_nbrsIn_iff G s at_.A x).mpr ⟨hxA, hs.2 _ _ hxs⟩
          · rw [List.mem_singleton.mp hz']; exact (mem_nbrsIn_iff G s at_.A y).mpr ⟨hy, hsy⟩)
      simp at hle; omega)
  let A' := at_.A.erase x
  have hA'len : A'.length = at_.A.length - 1 := List.length_erase_of_mem hxA
  have hA'ne : A' ≠ [] := by
    intro h; rw [h] at hA'len; simp at hA'len; omega
  let U := x :: at_.T.erase s
  have hUn : U.Nodup := List.nodup_cons.mpr
    ⟨fun h => at_.hAT_disj x hxA (List.mem_of_mem_erase h), at_.hTcut.1.erase s⟩
  have hUlen : U.length = k := by
    simp only [U, List.length_cons, List.length_erase_of_mem hsT]
    have := at_.hTlen; have := List.length_pos_of_mem hsT; omega
  have hbdy_sub : ∀ w ∈ bdy G A', w ∈ U := fun w hw => by
    obtain ⟨hwnA', y, hyA', hyw⟩ := (mem_bdy_iff G A' w).mp hw
    have hyA : y ∈ at_.A := List.mem_of_mem_erase hyA'
    have hynx : y ≠ x := fun e => by subst e; exact List.Nodup.not_mem_erase at_.hAn hyA'
    rcases at_.hcov w with hwA | hwB | hwT
    · by_cases hwx : w = x
      · exact hwx ▸ List.mem_cons_self
      · exact False.elim (hwnA' ((List.mem_erase_of_ne hwx).mpr hwA))
    · exact False.elim (at_.hAB_noE y hyA w hwB hyw)
    · have hws : w ≠ s := fun e => by subst e; exact hynx (huniq y hyA (hs.2 _ _ hyw))
      exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hws).mpr hwT)
  have hA2 := atLeast_two_of_sep hs hA'ne
    (fun h => at_.hAT_disj s (List.mem_of_mem_erase h) hsT)
    (fun h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact at_.hAT_disj s hxA hsT
      · exact List.Nodup.not_mem_erase at_.hTcut.1 h')
    (fun a ha h => by
      rcases List.mem_cons.mp h with rfl | ha'
      · exact False.elim (List.Nodup.not_mem_erase at_.hAn ha)
      · exact False.elim (at_.hAT_disj a (List.mem_of_mem_erase ha) (List.mem_of_mem_erase ha')))
    hbdy_sub
  have hUcut : IsCut G U := ⟨hUn, atLeast_le_comps_exact hs (complL_nodup U) (adjB_iff G)
    (fun u => (mem_complL_iff U u).symm) hA2⟩
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil A' hA'ne
  obtain ⟨_, _, _, _, _, hcov, _, _⟩ := allComps_spec hs (complL_nodup U) (adjB_iff G)
  have hy0U : y0 ∉ U := fun h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact List.Nodup.not_mem_erase at_.hAn hy0
    · exact at_.hAT_disj y0 (List.mem_of_mem_erase hy0) (List.mem_of_mem_erase h')
  obtain ⟨C, hCm, hy0C⟩ := hcov y0 ((mem_complL_iff U y0).mpr hy0U)
  have hCsub : ∀ z ∈ C, z ∈ A' := fun z hz => by
    obtain ⟨_, _, _, hcon, _, _, _, _⟩ := allComps_spec hs (complL_nodup U) (adjB_iff G)
    have hrr := Reach.of_reachIn (fun u hu => (mem_complL_iff U u).mp hu) (hcon C hCm y0 hy0C z hz)
    have hstay : ∀ {a b : Fin n}, Reach G U a b → a ∈ A' → b ∈ A' := by
      intro a b hr; induction hr with
      | refl _ => exact id
      | @step v w _ he hw ih =>
        intro ha'; apply Classical.byContradiction; intro hwn
        exact hw (hbdy_sub w ((mem_bdy_iff G A' w).mpr ⟨hwn, v, ih ha', he⟩))
    exact hstay hrr hy0
  have hClen : C.length ≤ A'.length := by
    obtain ⟨_, hnd, _, _, _, _, _, _⟩ := allComps_spec hs (complL_nodup U) (adjB_iff G)
    exact nodup_len_le_of_subset (hnd C hCm) hCsub
  have hmin_ge := at_.hA_min U hUcut hUlen C hCm
  omega

/-- Helper: if `S` separates nonempty `R` from `b` and `C` is the component of `G - S`
    containing `r ∈ R`, then `C ⊆ R`. -/
theorem comp_sub_of_bdy_sub {G : Rel n} (hs : Simple G) {R S C : List (Fin n)} {r : Fin n}
    (hrR : r ∈ R) (hC : C ∈ comps G S) (hrC : r ∈ C)
    (hbdy : ∀ w ∈ bdy G R, w ∈ S) : ∀ z ∈ C, z ∈ R := by
  obtain ⟨_, _, _, hcon, _, _, _, _⟩ := allComps_spec hs (complL_nodup S) (adjB_iff G)
  intro z hz
  have hrr := Reach.of_reachIn (fun u hu => (mem_complL_iff S u).mp hu) (hcon C hC r hrC z hz)
  have hstay : ∀ {a b : Fin n}, Reach G S a b → a ∈ R → b ∈ R := by
    intro a b hr; induction hr with
    | refl _ => exact id
    | @step v w _ he hw ih =>
      intro haR; apply Classical.byContradiction; intro hwn
      exact hw (hbdy w ((mem_bdy_iff G R w).mpr ⟨hwn, v, ih haR, he⟩))
  exact hstay hrr hrR

/-- Lemma 2.1 (Atom Property): if `k < 2 * |A|`, then no vertex of `A` is marked. -/
theorem atom_no_marked {G : Rel n} (hs : Simple G) (hcf : IsClawFree G) {k : Nat} (hk : 1 ≤ k)
    (hmin : ∀ U : List (Fin n), IsCut G U → k ≤ U.length)
    (at_ : AtomCtx G k) (hbig : k < 2 * at_.A.length) :
    ∀ x ∈ at_.A, ¬ Marked G k x := by
  intro x hxA ⟨U, hUcut, hUlen, hxU⟩
  obtain ⟨I, J, hIm, hJm, _, _, hIJ_disj, hIJ_noE, hcovU, _, _⟩ :=
    min_cut_two_comps hs hcf hk hmin hUcut hUlen
  obtain ⟨hneU, hndU, hsubU, _, hcloU, _, _, _⟩ := allComps_spec hs (complL_nodup U) (adjB_iff G)
  have hIn : I.Nodup := hndU I hIm
  have hJn : J.Nodup := hndU J hJm
  have hIge : at_.A.length ≤ I.length := at_.hA_min U hUcut hUlen I hIm
  have hJge : at_.A.length ≤ J.length := at_.hA_min U hUcut hUlen J hJm
  have hIU_disj : ∀ z ∈ I, z ∉ U := fun z hz => (mem_complL_iff U z).mp (hsubU I hIm z hz)
  have hJU_disj : ∀ z ∈ J, z ∉ U := fun z hz => (mem_complL_iff U z).mp (hsubU J hJm z hz)
  -- Helper for Case 1: M ⊆ U, L is the other side in {A, B}
  have hcase_sub : ∀ (M L : List (Fin n)),
      M.Nodup → at_.A.length ≤ M.length →
      (∀ z ∈ M, z ∈ U) → (∀ z ∈ L, z ∉ M) → (∀ z ∈ M, z ∉ at_.T) → (∀ z ∈ L, z ∉ at_.T) →
      (∀ z ∈ L, ∀ w ∈ M, ¬ G z w) → (∀ z : Fin n, z ∈ M ∨ z ∈ L ∨ z ∈ at_.T) → False := by
    intro M L hMn hMge hMU hLM hMT hLT hLM_noE hcovML
    have hsum_IT : (interL I at_.T).length + (interL J at_.T).length ≤ k := by
      have hnd := List.nodup_append.mpr ⟨interL_nodup I at_.T, interL_nodup J at_.T, fun a ha b hb e => by
        subst e; exact hIJ_disj a ((mem_interL_iff I at_.T a).mp ha).1 ((mem_interL_iff J at_.T a).mp hb).1⟩
      have hle := nodup_len_le_of_subset (ys := at_.T) hnd (fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact ((mem_interL_iff I at_.T a).mp h1).2
        · exact ((mem_interL_iff J at_.T a).mp h2).2)
      rw [List.length_append, at_.hTlen] at hle; exact hle
    have hpickIJ : ∃ (I' J' : List (Fin n)), I' ∈ comps G U ∧ J' ∈ comps G U ∧
        at_.A.length ≤ I'.length ∧ (∀ z ∈ I', z ∉ J') ∧ (∀ z ∈ I', z ∉ U) ∧ (∀ z ∈ J', z ∉ U) ∧
        J' ≠ [] ∧ 2 * (interL I' at_.T).length ≤ k := by
      by_cases h1 : 2 * (interL I at_.T).length ≤ k
      · exact ⟨I, J, hIm, hJm, hIge, hIJ_disj, hIU_disj, hJU_disj, hneU J hJm, h1⟩
      · exact ⟨J, I, hJm, hIm, hJge, fun z hz hi => hIJ_disj z hi hz, hJU_disj, hIU_disj, hneU I hIm, by omega⟩
    obtain ⟨I', J', hI'm, _, hI'ge, hdisj', hI'U, hJ'U, hJ'ne, hIT_le⟩ := hpickIJ
    let R' := interL I' L
    have hR'ne : R' ≠ [] := by
      have hsubI' : ∀ z ∈ I', z ∈ interL I' at_.T ++ R' := fun z hz => by
        rcases hcovML z with hM | hL | hT
        · exact False.elim (hI'U z hz (hMU z hM))
        · exact List.mem_append.mpr (.inr ((mem_interL_iff I' L z).mpr ⟨hz, hL⟩))
        · exact List.mem_append.mpr (.inl ((mem_interL_iff I' at_.T z).mpr ⟨hz, hT⟩))
      have hle := nodup_len_le_of_subset (hndU I' hI'm) hsubI'
      rw [List.length_append] at hle
      cases hR : R' with
      | nil => rw [hR] at hle; simp at hle; omega
      | cons _ _ => simp
    let S' := unionL (interL I' at_.T) (diffL U M)
    have hbdy_sub : ∀ w ∈ bdy G R', w ∈ S' := fun w hw => by
      obtain ⟨hwnR', y, hyR', hyw⟩ := (mem_bdy_iff G R' w).mp hw
      obtain ⟨hyI', hyL⟩ := (mem_interL_iff I' L y).mp hyR'
      apply (mem_unionL_iff _ _ w).mpr
      rcases hcovML w with hwM | hwL | hwT
      · exact False.elim (hLM_noE y hyL w hwM hyw)
      · have hwnI' : w ∉ I' := fun h => hwnR' ((mem_interL_iff I' L w).mpr ⟨h, hwL⟩)
        have hwU : w ∈ U := Classical.byContradiction (fun h => hwnI' (hcloU I' hI'm y hyI' w ((mem_complL_iff U w).mpr h) hyw))
        exact .inr ((mem_diffL_iff U M w).mpr ⟨hwU, hLM w hwL⟩)
      · by_cases hwI' : w ∈ I'
        · exact .inl ((mem_interL_iff I' at_.T w).mpr ⟨hwI', hwT⟩)
        · have hwU : w ∈ U := Classical.byContradiction (fun h => hwI' (hcloU I' hI'm y hyI' w ((mem_complL_iff U w).mpr h) hyw))
          exact .inr ((mem_diffL_iff U M w).mpr ⟨hwU, fun h => hMT w h hwT⟩)
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil J' hJ'ne
    have hA2 := atLeast_two_of_sep hs hR'ne
      (fun h => hdisj' j ((mem_interL_iff I' L j).mp h).1 hj)
      (fun h => by
        rcases (mem_unionL_iff _ _ j).mp h with h1 | h2
        · exact hdisj' j ((mem_interL_iff I' at_.T j).mp h1).1 hj
        · exact hJ'U j hj ((mem_diffL_iff U M j).mp h2).1)
      (fun a ha h => by
        obtain ⟨haI', haL⟩ := (mem_interL_iff I' L a).mp ha
        rcases (mem_unionL_iff _ _ a).mp h with h1 | h2
        · exact hLT a haL ((mem_interL_iff I' at_.T a).mp h1).2
        · exact hI'U a haI' ((mem_diffL_iff U M a).mp h2).1)
      hbdy_sub
    have hS'_le := hmin S' ⟨unionL_nodup _ _, atLeast_le_comps_exact hs (complL_nodup S') (adjB_iff G)
      (fun u => (mem_complL_iff S' u).symm) hA2⟩
    have hlen_S' : S'.length ≤ (interL I' at_.T).length + (diffL U M).length := by
      have h1 := union_add_inter_nodup (interL_nodup I' at_.T) (diffL_nodup U M)
      change S'.length + _ = _ at h1; omega
    have hlen_diff : (diffL U M).length + M.length = k := by
      have h1 := diff_add_inter_nodup (A := U) (B := M) hUcut.1
      have h2 := nodup_len_eq_of_iff (interL_nodup U M) hMn (fun z => by
        simp only [mem_interL_iff]; exact ⟨fun h => h.2, fun h => ⟨hMU z h, h⟩⟩)
      omega
    omega
  -- Case 1: A ⊆ U or B ⊆ U
  by_cases hAU : ∀ z ∈ at_.A, z ∈ U
  · exact hcase_sub at_.A at_.B at_.hAn (Nat.le_refl _) hAU (fun z hz ha => at_.hAB_disj z ha hz)
      at_.hAT_disj at_.hBT_disj (fun z hz w hw h => at_.hAB_noE w hw z hz (hs.2 _ _ h)) at_.hcov
  by_cases hBU : ∀ z ∈ at_.B, z ∈ U
  · exact hcase_sub at_.B at_.A at_.hBn at_.hAB_len hBU at_.hAB_disj
      at_.hBT_disj at_.hAT_disj at_.hAB_noE (fun z => (at_.hcov z).elim (.inr ∘ .inl) (fun h => h.elim .inl (.inr ∘ .inr)))
  -- Both A \ U and B \ U are nonempty
  have hexA : ∃ a ∈ at_.A, a ∉ U := Classical.byContradiction (fun h => hAU (fun z hz => Classical.byContradiction (fun hn => h ⟨z, hz, hn⟩)))
  have hexB : ∃ b ∈ at_.B, b ∉ U := Classical.byContradiction (fun h => hBU (fun z hz => Classical.byContradiction (fun hn => h ⟨z, hz, hn⟩)))
  -- Helper for crossing case: A ∩ I' ≠ ∅ and B ∩ J' ≠ ∅
  have hcase_cross : ∀ (I' J' : List (Fin n)), I' ∈ comps G U → J' ∈ comps G U →
      (∀ z ∈ I', z ∉ J') → (∀ z ∈ I', z ∉ U) → (∀ z ∈ J', z ∉ U) →
      (∃ a ∈ at_.A, a ∈ I') → (∃ b ∈ at_.B, b ∈ J') → False := by
    intro I' J' hI'm hJ'm hdisj' hI'U hJ'U ⟨a0, ha0A, ha0I'⟩ ⟨b0, hb0B, hb0J'⟩
    let S1 := unionL (interL at_.A U) (unionL (interL at_.T U) (interL at_.T I'))
    let S2 := unionL (interL at_.B U) (unionL (interL at_.T U) (interL at_.T J'))
    have hS1_bdy : ∀ w ∈ bdy G (interL at_.A I'), w ∈ S1 := fun w hw => by
      obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff G _ w).mp hw
      obtain ⟨hyA, hyI'⟩ := (mem_interL_iff at_.A I' y).mp hy
      apply (mem_unionL_iff _ _ w).mpr
      rcases at_.hcov w with hwA | hwB | hwT
      · have hwI' : w ∉ I' := fun h => hwn ((mem_interL_iff at_.A I' w).mpr ⟨hwA, h⟩)
        exact .inl ((mem_interL_iff at_.A U w).mpr ⟨hwA, Classical.byContradiction (fun h => hwI' (hcloU I' hI'm y hyI' w ((mem_complL_iff U w).mpr h) hyw))⟩)
      · exact False.elim (at_.hAB_noE y hyA w hwB hyw)
      · by_cases hwU : w ∈ U
        · exact .inr ((mem_unionL_iff _ _ w).mpr (.inl ((mem_interL_iff at_.T U w).mpr ⟨hwT, hwU⟩)))
        · exact .inr ((mem_unionL_iff _ _ w).mpr (.inr ((mem_interL_iff at_.T I' w).mpr ⟨hwT, hcloU I' hI'm y hyI' w ((mem_complL_iff U w).mpr hwU) hyw⟩)))
    have hS2_bdy : ∀ w ∈ bdy G (interL at_.B J'), w ∈ S2 := fun w hw => by
      obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff G _ w).mp hw
      obtain ⟨hyB, hyJ'⟩ := (mem_interL_iff at_.B J' y).mp hy
      apply (mem_unionL_iff _ _ w).mpr
      rcases at_.hcov w with hwA | hwB | hwT
      · exact False.elim (at_.hAB_noE w hwA y hyB (hs.2 _ _ hyw))
      · have hwJ' : w ∉ J' := fun h => hwn ((mem_interL_iff at_.B J' w).mpr ⟨hwB, h⟩)
        exact .inl ((mem_interL_iff at_.B U w).mpr ⟨hwB, Classical.byContradiction (fun h => hwJ' (hcloU J' hJ'm y hyJ' w ((mem_complL_iff U w).mpr h) hyw))⟩)
      · by_cases hwU : w ∈ U
        · exact .inr ((mem_unionL_iff _ _ w).mpr (.inl ((mem_interL_iff at_.T U w).mpr ⟨hwT, hwU⟩)))
        · exact .inr ((mem_unionL_iff _ _ w).mpr (.inr ((mem_interL_iff at_.T J' w).mpr ⟨hwT, hcloU J' hJ'm y hyJ' w ((mem_complL_iff U w).mpr hwU) hyw⟩)))
    have hA1 : AtLeast G S1 2 := atLeast_two_of_sep hs
      (List.ne_nil_of_mem ((mem_interL_iff at_.A I' a0).mpr ⟨ha0A, ha0I'⟩))
      (fun h => at_.hAB_disj b0 ((mem_interL_iff at_.A I' b0).mp h).1 hb0B)
      (fun h => by
        rcases (mem_unionL_iff _ _ b0).mp h with h1 | h2
        · exact at_.hAB_disj b0 ((mem_interL_iff at_.A U b0).mp h1).1 hb0B
        · rcases (mem_unionL_iff _ _ b0).mp h2 with h21 | h22
          · exact at_.hBT_disj b0 hb0B ((mem_interL_iff at_.T U b0).mp h21).1
          · exact at_.hBT_disj b0 hb0B ((mem_interL_iff at_.T I' b0).mp h22).1)
      (fun z hz h => by
        obtain ⟨hzA, hzI'⟩ := (mem_interL_iff at_.A I' z).mp hz
        rcases (mem_unionL_iff _ _ z).mp h with h1 | h2
        · exact hI'U z hzI' ((mem_interL_iff at_.A U z).mp h1).2
        · rcases (mem_unionL_iff _ _ z).mp h2 with h21 | h22
          · exact at_.hAT_disj z hzA ((mem_interL_iff at_.T U z).mp h21).1
          · exact at_.hAT_disj z hzA ((mem_interL_iff at_.T I' z).mp h22).1)
      hS1_bdy
    have hA2 : AtLeast G S2 2 := atLeast_two_of_sep hs
      (List.ne_nil_of_mem ((mem_interL_iff at_.B J' b0).mpr ⟨hb0B, hb0J'⟩))
      (fun h => at_.hAB_disj a0 ha0A ((mem_interL_iff at_.B J' a0).mp h).1)
      (fun h => by
        rcases (mem_unionL_iff _ _ a0).mp h with h1 | h2
        · exact at_.hAB_disj a0 ha0A ((mem_interL_iff at_.B U a0).mp h1).1
        · rcases (mem_unionL_iff _ _ a0).mp h2 with h21 | h22
          · exact at_.hAT_disj a0 ha0A ((mem_interL_iff at_.T U a0).mp h21).1
          · exact at_.hAT_disj a0 ha0A ((mem_interL_iff at_.T J' a0).mp h22).1)
      (fun z hz h => by
        obtain ⟨hzB, hzJ'⟩ := (mem_interL_iff at_.B J' z).mp hz
        rcases (mem_unionL_iff _ _ z).mp h with h1 | h2
        · exact hJ'U z hzJ' ((mem_interL_iff at_.B U z).mp h1).2
        · rcases (mem_unionL_iff _ _ z).mp h2 with h21 | h22
          · exact at_.hBT_disj z hzB ((mem_interL_iff at_.T U z).mp h21).1
          · exact at_.hBT_disj z hzB ((mem_interL_iff at_.T J' z).mp h22).1)
      hS2_bdy
    have hS1_cut : IsCut G S1 := ⟨unionL_nodup _ _, atLeast_le_comps_exact hs (complL_nodup S1) (adjB_iff G) (fun u => (mem_complL_iff S1 u).symm) hA1⟩
    have hS2_cut : IsCut G S2 := ⟨unionL_nodup _ _, atLeast_le_comps_exact hs (complL_nodup S2) (adjB_iff G) (fun u => (mem_complL_iff S2 u).symm) hA2⟩
    have hS1_ge : k ≤ S1.length := hmin S1 hS1_cut
    have hS2_ge : k ≤ S2.length := hmin S2 hS2_cut
    have hS1_le : S1.length ≤ (interL at_.A U).length + (interL at_.T U).length + (interL at_.T I').length := by
      have h1 := union_add_inter_nodup (interL_nodup at_.A U) (unionL_nodup (interL at_.T U) (interL at_.T I'))
      have h2 := union_add_inter_nodup (interL_nodup at_.T U) (interL_nodup at_.T I')
      change S1.length + _ = _ at h1; omega
    have hS2_le : S2.length ≤ (interL at_.B U).length + (interL at_.T U).length + (interL at_.T J').length := by
      have h1 := union_add_inter_nodup (interL_nodup at_.B U) (unionL_nodup (interL at_.T U) (interL at_.T J'))
      have h2 := union_add_inter_nodup (interL_nodup at_.T U) (interL_nodup at_.T J')
      change S2.length + _ = _ at h1; omega
    have hU_sum : (interL at_.A U).length + (interL at_.B U).length + (interL at_.T U).length = k := by
      have hnd := List.nodup_append.mpr ⟨interL_nodup at_.A U,
        List.nodup_append.mpr ⟨interL_nodup at_.B U, interL_nodup at_.T U, fun z hz w hw e => by
          subst e; exact at_.hBT_disj z ((mem_interL_iff at_.B U z).mp hz).1 ((mem_interL_iff at_.T U z).mp hw).1⟩,
        fun z hz w hw e => by
          subst e; rcases List.mem_append.mp hw with h1 | h2
          · exact at_.hAB_disj z ((mem_interL_iff at_.A U z).mp hz).1 ((mem_interL_iff at_.B U z).mp h1).1
          · exact at_.hAT_disj z ((mem_interL_iff at_.A U z).mp hz).1 ((mem_interL_iff at_.T U z).mp h2).1⟩
      have heq := nodup_len_eq_of_iff hnd hUcut.1 (fun z => by
        simp only [List.mem_append, mem_interL_iff]
        constructor
        · rintro (h | h | h); exact h.2; exact h.2; exact h.2
        · intro hz; rcases at_.hcov z with hA | hB | hT; exact .inl ⟨hA, hz⟩; exact .inr (.inl ⟨hB, hz⟩); exact .inr (.inr ⟨hT, hz⟩))
      rw [List.length_append, List.length_append, hUlen] at heq; omega
    have hT_sum : (interL at_.T U).length + (interL at_.T I').length + (interL at_.T J').length ≤ k := by
      have hnd := List.nodup_append.mpr ⟨interL_nodup at_.T U,
        List.nodup_append.mpr ⟨interL_nodup at_.T I', interL_nodup at_.T J', fun z hz w hw e => by
          subst e; exact hdisj' z ((mem_interL_iff at_.T I' z).mp hz).2 ((mem_interL_iff at_.T J' z).mp hw).2⟩,
        fun z hz w hw e => by
          subst e; rcases List.mem_append.mp hw with h1 | h2
          · exact hI'U z ((mem_interL_iff at_.T I' z).mp h1).2 ((mem_interL_iff at_.T U z).mp hz).2
          · exact hJ'U z ((mem_interL_iff at_.T J' z).mp h2).2 ((mem_interL_iff at_.T U z).mp hz).2⟩
      have hle := nodup_len_le_of_subset (ys := at_.T) hnd (fun z hz => by
        rcases List.mem_append.mp hz with h1 | h2
        · exact ((mem_interL_iff at_.T U z).mp h1).1
        · rcases List.mem_append.mp h2 with h21 | h22
          · exact ((mem_interL_iff at_.T I' z).mp h21).1
          · exact ((mem_interL_iff at_.T J' z).mp h22).1)
      rw [List.length_append, List.length_append, at_.hTlen] at hle; omega
    have hS1_eq : S1.length = k := by omega
    have ha0_notS1 : a0 ∉ S1 := fun h => by
      rcases (mem_unionL_iff _ _ a0).mp h with h1 | h2
      · exact hI'U a0 ha0I' ((mem_interL_iff at_.A U a0).mp h1).2
      · rcases (mem_unionL_iff _ _ a0).mp h2 with h21 | h22
        · exact at_.hAT_disj a0 ha0A ((mem_interL_iff at_.T U a0).mp h21).1
        · exact at_.hAT_disj a0 ha0A ((mem_interL_iff at_.T I' a0).mp h22).1
    obtain ⟨_, hnd1, _, _, _, hcov1, _, _⟩ := allComps_spec hs (complL_nodup S1) (adjB_iff G)
    obtain ⟨C, hCm, ha0C⟩ := hcov1 a0 ((mem_complL_iff S1 a0).mpr ha0_notS1)
    have hCsub := comp_sub_of_bdy_sub hs ((mem_interL_iff at_.A I' a0).mpr ⟨ha0A, ha0I'⟩) hCm ha0C hS1_bdy
    have hC_lt : C.length < at_.A.length := by
      have h1 := nodup_len_le_of_subset (hnd1 C hCm) hCsub
      have h2 := nodup_len_lt_of_ssubset (interL_nodup at_.A I')
        (fun z hz => ((mem_interL_iff at_.A I' z).mp hz).1) hxA
        (fun h => hI'U x ((mem_interL_iff at_.A I' x).mp h).2 hxU)
      omega
    have := at_.hA_min S1 hS1_cut hS1_eq C hCm
    omega
  by_cases hAI : ∃ a ∈ at_.A, a ∈ I
  · by_cases hBJ : ∃ b ∈ at_.B, b ∈ J
    · exact hcase_cross I J hIm hJm hIJ_disj hIU_disj hJU_disj hAI hBJ
    · -- All of A \ U and B \ U lie in I, so J ⊆ T
      have hJ_sub_T : ∀ z ∈ J, z ∈ at_.T := fun z hz => by
        rcases at_.hcov z with hA | hB | hT
        · exact False.elim (by
            obtain ⟨a, haA, haI⟩ := hAI
            have hBJ' : ∃ b ∈ at_.B, b ∈ I := by
              obtain ⟨b, hbB, hbU⟩ := hexB
              rcases hcovU b with h1 | h2 | h3
              · exact ⟨b, hbB, h1⟩
              · exact False.elim (hBJ ⟨b, hbB, h2⟩)
              · exact False.elim (hbU h3)
            exact hcase_cross J I hJm hIm (fun w hw hi => hIJ_disj w hi hw) hJU_disj hIU_disj ⟨z, hA, hz⟩ hBJ')
        · exact False.elim (hBJ ⟨z, hB, hz⟩)
        · exact hT
      have hTJ_lt : 2 * (diffL at_.T J).length < k := by
        have h1 := diff_add_inter_nodup (A := at_.T) (B := J) at_.hTcut.1
        have h2 := nodup_len_eq_of_iff (interL_nodup at_.T J) hJn (fun z => by
          simp only [mem_interL_iff]; exact ⟨fun h => h.2, fun h => ⟨hJ_sub_T z h, h⟩⟩)
        rw [at_.hTlen] at h1; omega
      have hsum_LU : (interL at_.A U).length + (interL at_.B U).length ≤ k := by
        have hnd := List.nodup_append.mpr ⟨interL_nodup at_.A U, interL_nodup at_.B U, fun a ha b hb e => by
          subst e; exact at_.hAB_disj a ((mem_interL_iff at_.A U a).mp ha).1 ((mem_interL_iff at_.B U a).mp hb).1⟩
        have hle := nodup_len_le_of_subset (ys := U) hnd (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact ((mem_interL_iff at_.A U a).mp h1).2
          · exact ((mem_interL_iff at_.B U a).mp h2).2)
        rw [List.length_append, hUlen] at hle; exact hle
      have hcase_J_in_T : ∀ (L : List (Fin n)), (∃ l ∈ L, l ∉ U) →
          (∀ z ∈ L, z ∉ at_.T) → (∀ z ∈ L, ∀ w ∈ at_.T, True) →
          (∀ z ∈ L, ∀ w : Fin n, G z w → w ∈ L ∨ w ∈ at_.T) →
          2 * (interL L U).length ≤ k → False := by
        intro L ⟨l0, hl0L, hl0U⟩ hLT _ hLadj hLU_le
        have hl0I : l0 ∈ I := by
          rcases hcovU l0 with h1 | h2 | h3
          · exact h1
          · exact False.elim (hLT l0 hl0L (hJ_sub_T l0 h2))
          · exact False.elim (hl0U h3)
        let S' := unionL (interL L U) (diffL at_.T J)
        have hbdy_sub : ∀ w ∈ bdy G (interL L I), w ∈ S' := fun w hw => by
          obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff G _ w).mp hw
          obtain ⟨hyL, hyI⟩ := (mem_interL_iff L I y).mp hy
          apply (mem_unionL_iff _ _ w).mpr
          rcases hLadj y hyL w hyw with hwL | hwT
          · have hwI : w ∉ I := fun h => hwn ((mem_interL_iff L I w).mpr ⟨hwL, h⟩)
            exact .inl ((mem_interL_iff L U w).mpr ⟨hwL, Classical.byContradiction (fun h => hwI (hcloU I hIm y hyI w ((mem_complL_iff U w).mpr h) hyw))⟩)
          · exact .inr ((mem_diffL_iff at_.T J w).mpr ⟨hwT, fun hwJ => hIJ_noE y hyI w hwJ hyw⟩)
        obtain ⟨j0, hj0⟩ := List.exists_mem_of_ne_nil J (hneU J hJm)
        have hA2 := atLeast_two_of_sep hs
          (List.ne_nil_of_mem ((mem_interL_iff L I l0).mpr ⟨hl0L, hl0I⟩))
          (fun h => hIJ_disj j0 ((mem_interL_iff L I j0).mp h).2 hj0)
          (fun h => by
            rcases (mem_unionL_iff _ _ j0).mp h with h1 | h2
            · exact hJU_disj j0 hj0 ((mem_interL_iff L U j0).mp h1).2
            · exact ((mem_diffL_iff at_.T J j0).mp h2).2 hj0)
          (fun z hz h => by
            obtain ⟨hzL, hzI⟩ := (mem_interL_iff L I z).mp hz
            rcases (mem_unionL_iff _ _ z).mp h with h1 | h2
            · exact hIU_disj z hzI ((mem_interL_iff L U z).mp h1).2
            · exact hLT z hzL ((mem_diffL_iff at_.T J z).mp h2).1)
          hbdy_sub
        have hge := hmin S' ⟨unionL_nodup _ _, atLeast_le_comps_exact hs (complL_nodup S') (adjB_iff G) (fun u => (mem_complL_iff S' u).symm) hA2⟩
        have hlen := union_add_inter_nodup (interL_nodup L U) (diffL_nodup at_.T J)
        change S'.length + _ = _ at hlen
        omega
      by_cases hA_le : 2 * (interL at_.A U).length ≤ k
      · exact hcase_J_in_T at_.A hexA at_.hAT_disj (fun _ _ _ _ => trivial)
          (fun z hz w hzw => by rcases at_.hcov w with h1 | h2 | h3; exact .inl h1; exact False.elim (at_.hAB_noE z hz w h2 hzw); exact .inr h3) hA_le
      · exact hcase_J_in_T at_.B hexB at_.hBT_disj (fun _ _ _ _ => trivial)
          (fun z hz w hzw => by rcases at_.hcov w with h1 | h2 | h3; exact False.elim (at_.hAB_noE w h1 z hz (hs.2 _ _ hzw)); exact .inl h2; exact .inr h3) (by omega)
  · by_cases hBJ : ∃ b ∈ at_.B, b ∈ J
    · by_cases hAJ : ∃ a ∈ at_.A, a ∈ J
      · -- All of A \ U and B \ U lie in J, so I ⊆ T (symmetric to above!)
        have hI_sub_T : ∀ z ∈ I, z ∈ at_.T := fun z hz => by
          rcases at_.hcov z with hA | hB | hT
          · exact False.elim (hAI ⟨z, hA, hz⟩)
          · exact False.elim (hcase_cross J I hJm hIm (fun w hw hi => hIJ_disj w hi hw) hJU_disj hIU_disj hAJ ⟨z, hB, hz⟩)
          · exact hT
        have hTI_lt : 2 * (diffL at_.T I).length < k := by
          have h1 := diff_add_inter_nodup (A := at_.T) (B := I) at_.hTcut.1
          have h2 := nodup_len_eq_of_iff (interL_nodup at_.T I) hIn (fun z => by
            simp only [mem_interL_iff]; exact ⟨fun h => h.2, fun h => ⟨hI_sub_T z h, h⟩⟩)
          rw [at_.hTlen] at h1; omega
        have hsum_LU : (interL at_.A U).length + (interL at_.B U).length ≤ k := by
          have hnd := List.nodup_append.mpr ⟨interL_nodup at_.A U, interL_nodup at_.B U, fun a ha b hb e => by
            subst e; exact at_.hAB_disj a ((mem_interL_iff at_.A U a).mp ha).1 ((mem_interL_iff at_.B U a).mp hb).1⟩
          have hle := nodup_len_le_of_subset (ys := U) hnd (fun a ha => by
            rcases List.mem_append.mp ha with h1 | h2
            · exact ((mem_interL_iff at_.A U a).mp h1).2
            · exact ((mem_interL_iff at_.B U a).mp h2).2)
          rw [List.length_append, hUlen] at hle; exact hle
        have hcase_I_in_T : ∀ (L : List (Fin n)), (∃ l ∈ L, l ∉ U) →
            (∀ z ∈ L, z ∉ at_.T) →
            (∀ z ∈ L, ∀ w : Fin n, G z w → w ∈ L ∨ w ∈ at_.T) →
            2 * (interL L U).length ≤ k → False := by
          intro L ⟨l0, hl0L, hl0U⟩ hLT hLadj hLU_le
          have hl0J : l0 ∈ J := by
            rcases hcovU l0 with h1 | h2 | h3
            · exact False.elim (hLT l0 hl0L (hI_sub_T l0 h1))
            · exact h2
            · exact False.elim (hl0U h3)
          let S' := unionL (interL L U) (diffL at_.T I)
          have hbdy_sub : ∀ w ∈ bdy G (interL L J), w ∈ S' := fun w hw => by
            obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff G _ w).mp hw
            obtain ⟨hyL, hyJ⟩ := (mem_interL_iff L J y).mp hy
            apply (mem_unionL_iff _ _ w).mpr
            rcases hLadj y hyL w hyw with hwL | hwT
            · have hwJ : w ∉ J := fun h => hwn ((mem_interL_iff L J w).mpr ⟨hwL, h⟩)
              exact .inl ((mem_interL_iff L U w).mpr ⟨hwL, Classical.byContradiction (fun h => hwJ (hcloU J hJm y hyJ w ((mem_complL_iff U w).mpr h) hyw))⟩)
            · exact .inr ((mem_diffL_iff at_.T I w).mpr ⟨hwT, fun hwI => hIJ_noE w hwI y hyJ (hs.2 _ _ hyw)⟩)
          obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil I (hneU I hIm)
          have hA2 := atLeast_two_of_sep hs
            (List.ne_nil_of_mem ((mem_interL_iff L J l0).mpr ⟨hl0L, hl0J⟩))
            (fun h => hIJ_disj i0 hi0 ((mem_interL_iff L J i0).mp h).2)
            (fun h => by
              rcases (mem_unionL_iff _ _ i0).mp h with h1 | h2
              · exact hIU_disj i0 hi0 ((mem_interL_iff L U i0).mp h1).2
              · exact ((mem_diffL_iff at_.T I i0).mp h2).2 hi0)
            (fun z hz h => by
              obtain ⟨hzL, hzJ⟩ := (mem_interL_iff L J z).mp hz
              rcases (mem_unionL_iff _ _ z).mp h with h1 | h2
              · exact hJU_disj z hzJ ((mem_interL_iff L U z).mp h1).2
              · exact hLT z hzL ((mem_diffL_iff at_.T I z).mp h2).1)
            hbdy_sub
          have hge := hmin S' ⟨unionL_nodup _ _, atLeast_le_comps_exact hs (complL_nodup S') (adjB_iff G) (fun u => (mem_complL_iff S' u).symm) hA2⟩
          have hlen := union_add_inter_nodup (interL_nodup L U) (diffL_nodup at_.T I)
          change S'.length + _ = _ at hlen
          omega
        by_cases hA_le : 2 * (interL at_.A U).length ≤ k
        · exact hcase_I_in_T at_.A hexA at_.hAT_disj
            (fun z hz w hzw => by rcases at_.hcov w with h1 | h2 | h3; exact .inl h1; exact False.elim (at_.hAB_noE z hz w h2 hzw); exact .inr h3) hA_le
        · exact hcase_I_in_T at_.B hexB at_.hBT_disj
            (fun z hz w hzw => by rcases at_.hcov w with h1 | h2 | h3; exact False.elim (at_.hAB_noE w h1 z hz (hs.2 _ _ hzw)); exact .inl h2; exact .inr h3) (by omega)
      · obtain ⟨a, haA, haU⟩ := hexA
        rcases hcovU a with h1 | h2 | h3
        · exact False.elim (hAI ⟨a, haA, h1⟩)
        · exact False.elim (hAJ ⟨a, haA, h2⟩)
        · exact False.elim (haU h3)
    · obtain ⟨b, hbB, hbU⟩ := hexB
      obtain ⟨a, haA, haU⟩ := hexA
      have haJ : a ∈ J := by
        rcases hcovU a with h1 | h2 | h3
        · exact False.elim (hAI ⟨a, haA, h1⟩)
        · exact h2
        · exact False.elim (haU h3)
      have hbI : b ∈ I := by
        rcases hcovU b with h1 | h2 | h3
        · exact h1
        · exact False.elim (hBJ ⟨b, hbB, h2⟩)
        · exact False.elim (hbU h3)
      exact hcase_cross J I hJm hIm (fun w hw hi => hIJ_disj w hi hw) hJU_disj hIU_disj ⟨a, haA, haJ⟩ ⟨b, hbB, hbI⟩

end AtomSection

end ClawFree
