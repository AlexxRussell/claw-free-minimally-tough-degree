module
public import ClawFree.Witness

/-! Upper bound `minDeg G <= ceil(3t) - 2` for finite simple connected noncomplete
    claw-free minimally `t`-tough graphs with `t >= 2` (Sections 4, 5, 6 of the paper),
    plus the exact `t = 2` corollary and the `t = 8` specialization. -/
@[expose] public section
namespace ClawFree

noncomputable section UpperBoundSection
variable {n : Nat}

/-- Bundled proof-by-contradiction context for Sections 4 to 6. -/
private structure Ctx (n : Nat) where
  G : Rel n
  hs : Simple G
  hcf : IsClawFree G
  k : Nat
  p0 : Nat
  hk4 : 4 ≤ k
  hp1 : 1 ≤ p0
  hk_par : k = 2 * p0 + 1 ∨ k = 2 * p0 + 2
  hp_odd : k = 2 * p0 + 1 → 2 ≤ p0
  ht : Tough G k 2
  hcrit : ∀ u v : Fin n, G u v → ¬ Tough (deleteEdge G u v) k 2
  hmin : ∀ U : List (Fin n), IsCut G U → k ≤ U.length
  hδ : k + p0 ≤ minDeg G
  at_ : AtomCtx G k

private def Ctx.n0 (C : Ctx n) : Nat := C.k + C.p0 + 1

private theorem Ctx.cNbrs_ge (C : Ctx n) (x : Fin n) : C.n0 ≤ (cNbrs C.G x).length := by
  rw [cNbrs_len C.hs x]
  have := minDeg_le_Deg (G := C.G) x
  have := C.hδ
  dsimp [Ctx.n0]; omega

private theorem Ctx.nbrs_ge (C : Ctx n) (x : Fin n) : C.k + C.p0 ≤ (nbrs C.G x).length := by
  rw [← deg_eq_nbrs_len]
  exact Nat.le_trans C.hδ (minDeg_le_Deg (G := C.G) x)

private theorem Ctx.atom_ge (C : Ctx n) : C.p0 + 1 ≤ C.at_.A.length :=
  atom_size_ge C.hs C.at_ C.hδ

private theorem Ctx.T_nbrs_ge2 (C : Ctx n) {s : Fin n} (hsT : s ∈ C.at_.T) :
    2 ≤ (nbrsIn C.G s C.at_.A).length :=
  atom_T_nbrs_ge2 C.hs C.hp1 C.at_ C.hδ C.atom_ge hsT

private theorem Ctx.T_clique (C : Ctx n) {s : Fin n} (hsT : s ∈ C.at_.T) :
    ∀ x ∈ nbrsIn C.G s C.at_.A, ∀ y ∈ nbrsIn C.G s C.at_.A, x ≠ y → C.G x y :=
  atom_T_nbrs_clique C.hs C.hcf C.at_ hsT

private def Ctx.get_wit (C : Ctx n) {u v : Fin n} (huv : C.G u v) :
    EdgeWitness C.G C.k C.p0 u v :=
  Classical.choice (exists_edge_witness C.hs C.hk_par C.ht huv (C.hcrit u v huv))

private theorem Ctx.edge_cNbrs_eq (C : Ctx n) {u v : Fin n} (huv : C.G u v) :
    (pairW C.G u v).length + 2 = (unionL (cNbrs C.G u) (cNbrs C.G v)).length :=
  pairW_len_add_2 C.hs huv

private theorem Ctx.union_sub_diff {X Y : List (Fin n)} (hX : X.Nodup) (hY : Y.Nodup) :
    (unionL X Y).length = X.length + (diffL Y X).length := by
  have h1 := union_add_inter_nodup hX hY
  have h2 := diff_add_inter_nodup (A := Y) (B := X) hY
  have h3 := nodup_len_eq_of_iff (interL_nodup X Y) (interL_nodup Y X)
    (fun z => by simp [mem_interL_iff, And.comm])
  omega

private theorem Ctx.diff_eq_of_union {X Y : List (Fin n)} (hX : X.Nodup) (hY : Y.Nodup) :
    (diffL X Y).length + (unionL X Y).length = (diffL X Y).length + Y.length + (diffL X Y).length := by
  have h1 := Ctx.union_sub_diff hY hX
  have h2 := nodup_len_eq_of_iff (unionL_nodup X Y) (unionL_nodup Y X)
    (fun z => by simp [mem_unionL_iff, Or.comm])
  omega

private theorem Ctx.diff_le_of_union (C : Ctx n) {x y : Fin n} {m : Nat}
    (hu : (unionL (cNbrs C.G x) (cNbrs C.G y)).length ≤ C.n0 + m) :
    (diffL (cNbrs C.G x) (cNbrs C.G y)).length ≤ m := by
  have h1 := Ctx.union_sub_diff (cNbrs_nodup C.G y) (cNbrs_nodup C.G x)
  have h2 := nodup_len_eq_of_iff (unionL_nodup (cNbrs C.G x) (cNbrs C.G y))
    (unionL_nodup (cNbrs C.G y) (cNbrs C.G x)) (fun z => by simp [mem_unionL_iff, Or.comm])
  have h3 := C.cNbrs_ge y
  omega

private theorem Ctx.diff_tri {X Y Z : List (Fin n)} (hX : X.Nodup) :
    (diffL X Z).length ≤ (diffL X Y).length + (diffL Y Z).length := by
  have hsub : ∀ w ∈ diffL X Z, w ∈ unionL (diffL X Y) (diffL Y Z) := fun w hw => by
    obtain ⟨hwX, hwZ⟩ := (mem_diffL_iff X Z w).mp hw
    apply (mem_unionL_iff _ _ w).mpr
    by_cases hwY : w ∈ Y
    · exact .inr ((mem_diffL_iff Y Z w).mpr ⟨hwY, hwZ⟩)
    · exact .inl ((mem_diffL_iff X Y w).mpr ⟨hwX, hwY⟩)
  have h1 := nodup_len_le_of_subset (diffL_nodup X Z) hsub
  have h2 := union_add_inter_nodup (diffL_nodup X Y) (diffL_nodup Y Z)
  have _ := hX; omega

private theorem Ctx.diff_add_inter {X Y : List (Fin n)} (hX : X.Nodup) :
    (diffL X Y).length + (interL X Y).length = X.length :=
  diff_add_inter_nodup hX

private theorem list_sum_ge_of_subset {xs ys : List (Fin n)} (hxn : xs.Nodup)
    (hsub : ∀ x ∈ xs, x ∈ ys) (f : Fin n → Nat) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a r ih =>
    rw [List.nodup_cons] at hxn
    have hay : a ∈ ys := hsub a List.mem_cons_self
    have hsplit : (ys.map f).sum = f a + ((ys.erase a).map f).sum := by
      have aux : ∀ l : List (Fin n), a ∈ l → (l.map f).sum = f a + ((l.erase a).map f).sum := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons b rb ihb =>
          intro hm; by_cases hba : b = a
          · subst hba; simp
          · have hr := (List.mem_cons.mp hm).resolve_left (fun e => hba e.symm)
            have := ihb hr
            simp only [List.erase_cons, show (b == a) = false by simp [hba], Bool.false_eq_true,
              ↓reduceIte, List.map_cons, List.sum_cons, this]
            omega
      exact aux ys hay
    have hih := ih hxn.2 (fun x hx => (List.mem_erase_of_ne (fun (e : x = a) => hxn.1 (e ▸ hx))).mpr (hsub x (List.mem_cons_of_mem _ hx)))
    simp only [List.map_cons, List.sum_cons]; omega

/-- In a witness `wt` for `uv`, any `y` adjacent to both `u` and `v` lies in `wt.S`. -/
private theorem mem_S_of_common {G : Rel n} (hs : Simple G) {k p0 : Nat} {u v y : Fin n}
    (wt : EdgeWitness G k p0 u v) (huy : G u y) (hvy : G v y) : y ∈ wt.S := by
  rcases wt.hcov y with hS | hU | hV | ⟨D, hD, hD'⟩
  · exact hS
  · exact False.elim (hs.1 u (by have e := (wt.hUV_only_e y hU v wt.hvV (hs.2 _ _ hvy)).1; exact e ▸ huy))
  · exact False.elim (hs.1 v (by have e := (wt.hUV_only_e u wt.huU y hV huy).2; exact e ▸ hvy))
  · exact False.elim (wt.hDs_noE_U D hD y hD' u wt.huU (hs.2 _ _ huy))

/-- Section 4a: exclude `|A| = p0 + 1`. -/
private theorem exclude_a_eq_p1 (C : Ctx n) (ha : C.at_.A.length = C.p0 + 1) : False := by
  have hAT_n : (C.at_.A ++ C.at_.T).Nodup := List.nodup_append.mpr
    ⟨C.at_.hAn, C.at_.hTcut.1, fun a ha' t ht e => C.at_.hAT_disj a ha' (e ▸ ht)⟩
  have hcN_eq : ∀ x ∈ C.at_.A, ∀ w, w ∈ cNbrs C.G x ↔ w ∈ C.at_.A ∨ w ∈ C.at_.T := by
    intro x hx
    have hsub : ∀ w ∈ cNbrs C.G x, w ∈ C.at_.A ++ C.at_.T := fun w hw => by
      rcases (mem_cNbrs_iff C.G x w).mp hw with rfl | hxw
      · exact List.mem_append.mpr (.inl hx)
      · rcases C.at_.hcov w with hA | hB | hT
        · exact List.mem_append.mpr (.inl hA)
        · exact False.elim (C.at_.hAB_noE x hx w hB hxw)
        · exact List.mem_append.mpr (.inr hT)
    have hge := C.cNbrs_ge x
    have hle := nodup_len_le_of_subset (cNbrs_nodup C.G x) hsub
    rw [List.length_append, ha, C.at_.hTlen] at hle
    have hlen : (cNbrs C.G x).length = (C.at_.A ++ C.at_.T).length := by
      rw [List.length_append, ha, C.at_.hTlen]; dsimp [Ctx.n0] at hge; omega
    have hiff := nodup_sub_eq_iff (cNbrs_nodup C.G x) hAT_n hsub hlen
    intro w; rw [hiff w, List.mem_append]
  have hA_cliq : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, x ≠ y → C.G x y := fun x hx y hy hne => by
    rcases (mem_cNbrs_iff C.G x y).mp ((hcN_eq x hx y).mpr (.inl hy)) with he | h
    · exact False.elim (hne he.symm)
    · exact h
  have hAT_all : ∀ x ∈ C.at_.A, ∀ s ∈ C.at_.T, C.G x s := fun x hx s hsT => by
    rcases (mem_cNbrs_iff C.G x s).mp ((hcN_eq x hx s).mpr (.inr hsT)) with he | h
    · exact False.elim (C.at_.hAT_disj x hx (he ▸ hsT))
    · exact h
  -- Every s ∈ T has |N_B(s)| = 1 and |N_T(s)| >= k - 2
  have hT_deg : ∀ s ∈ C.at_.T, (nbrsIn C.G s C.at_.T).length ≥ C.k - 2 := by
    intro s hsT
    obtain ⟨x, hxA⟩ := List.exists_mem_of_ne_nil C.at_.A C.at_.hAne
    have hxs : C.G x s := hAT_all x hxA s hsT
    have wt := C.get_wit hxs
    have hAx_S : ∀ y ∈ C.at_.A.erase x, y ∈ wt.S := fun y hy => by
      have hyA := List.mem_of_mem_erase hy
      have hne : y ≠ x := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hAn hy
      exact mem_S_of_common C.hs wt (hA_cliq x hxA y hyA hne.symm) (C.hs.2 _ _ (hAT_all y hyA s hsT))
    -- Rule out type (i)
    have hpair_cond : ¬ (2 ≤ wt.U.length ∨ 2 ≤ wt.V.length) := fun hmax => by
      obtain ⟨h2U, h2V, _, _⟩ := witness_type_i C.hs C.hcf C.hk_par C.hp_odd C.hp1 C.hmin C.hδ hxs wt hmax
      let U' := if 2 ≤ wt.U.length then wt.U.erase x else wt.U
      let V' := if 2 ≤ wt.V.length then wt.V.erase s else wt.V
      let allSets := U' :: V' :: wt.Ds
      have hno_hit_V' : ∀ y ∈ C.at_.A.erase x, V'.any (fun z => adjB C.G y z) = false := fun y hy => by
        cases hh : V'.any (fun z => adjB C.G y z)
        · rfl
        · exfalso; rcases List.any_eq_true.mp hh with ⟨z, hzV', hyz⟩
          have hzV : z ∈ wt.V := by unfold V' at hzV'; rw [ite_eq_left h2V] at hzV'; exact List.mem_of_mem_erase hzV'
          have hzs : z ≠ s := fun e => by subst e; unfold V' at hzV'; rw [ite_eq_left h2V] at hzV'; exact List.Nodup.not_mem_erase wt.hVn hzV'
          have hyA := List.mem_of_mem_erase hy
          have hxz : C.G x z := by
            rcases (hcN_eq y hyA z).mp ((mem_cNbrs_iff C.G y z).mpr (.inr ((adjB_iff C.G y z).mp hyz))) with h | h
            · rcases (mem_cNbrs_iff C.G x z).mp ((hcN_eq x hxA z).mpr (.inl h)) with e | h'
              · exact False.elim (wt.hUV_disj x wt.huU (e ▸ hzV))
              · exact h'
            · exact hAT_all x hxA z h
          exact hzs (wt.hUV_only_e x wt.huU z hzV hxz).2
      have hno_hit_D : ∀ y ∈ C.at_.A.erase x, ∀ D ∈ wt.Ds, D.any (fun z => adjB C.G y z) = false := fun y hy D hD => by
        cases hh : D.any (fun z => adjB C.G y z)
        · rfl
        · exfalso; rcases List.any_eq_true.mp hh with ⟨z, hzD, hyz⟩
          have hyA := List.mem_of_mem_erase hy
          rcases (hcN_eq y hyA z).mp ((mem_cNbrs_iff C.G y z).mpr (.inr ((adjB_iff C.G y z).mp hyz))) with hzA | hzT
          · have hxz : C.G x z := by
              by_cases e : x = z
              · exact False.elim (wt.hDs_U D hD x (e ▸ hzD) wt.huU)
              · exact hA_cliq x hxA z hzA e
            exact wt.hDs_noE_U D hD z hzD x wt.huU (C.hs.2 _ _ hxz)
          · exact wt.hDs_noE_U D hD z hzD x wt.huU (C.hs.2 _ _ (hAT_all x hxA z hzT))
      -- Bound deficits directly by double counting
      have hdef_Ax : ∀ y ∈ C.at_.A.erase x, 1 ≤ 2 - (allSets.filter (fun E => E.any (fun z => adjB C.G y z))).length := fun y hy => by
        have hle1 : (allSets.filter (fun E => E.any (fun z => adjB C.G y z))).length ≤ 1 := by
          change ((U' :: V' :: wt.Ds).filter _).length ≤ 1
          rw [List.filter_cons, List.filter_cons, hno_hit_V' y hy]
          have hDnil : wt.Ds.filter (fun E => E.any (fun z => adjB C.G y z)) = [] :=
            List.filter_eq_nil_iff.mpr (fun D hD => by simp [hno_hit_D y hy D hD])
          rw [hDnil]; by_cases h : U'.any (fun z => adjB C.G y z) = true <;> simp [h]
        omega
      let NS (E : List (Fin n)) := wt.S.filter (fun t => E.any (fun z => adjB C.G t z))
      have hNS_U' : C.k - 1 ≤ (NS U').length := by
        have hb : ∀ w ∈ bdy C.G U', w ∈ x :: NS U' := fun w hw => by
          obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff C.G U' w).mp hw
          have hyU : y ∈ wt.U := by unfold U' at hy; rw [ite_eq_left h2U] at hy; exact List.mem_of_mem_erase hy
          by_cases hwx : w = x; · exact hwx ▸ List.mem_cons_self
          · have hwS : w ∈ wt.S := by
              by_cases hwU : w ∈ wt.U
              · exact False.elim (hwn (by unfold U'; rw [ite_eq_left h2U]; exact (List.mem_erase_of_ne hwx).mpr hwU))
              · rcases wt.hbdyU w ((mem_bdy_iff C.G wt.U w).mpr ⟨hwU, y, hyU, hyw⟩) with h1 | hS
                · exfalso; unfold U' at hy; rw [ite_eq_left h2U] at hy
                  exact List.Nodup.not_mem_erase wt.hUn ((wt.hUV_only_e y hyU w (h1 ▸ wt.hvV) hyw).1 ▸ hy)
                · exact hS
            exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨y, hy, (adjB_iff C.G w y).mpr (C.hs.2 _ _ hyw)⟩⟩)
        have hU'ne : U' ≠ [] := by unfold U'; rw [ite_eq_left h2U]; have := List.length_erase_of_mem wt.huU; intro h; rw [h] at this; simp at this; omega
        have hV'ne : V' ≠ [] := by unfold V'; rw [ite_eq_left h2V]; have := List.length_erase_of_mem wt.hvV; intro h; rw [h] at this; simp at this; omega
        obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil V' hV'ne
        have hv0V : v0 ∈ wt.V := by unfold V' at hv0; rw [ite_eq_left h2V] at hv0; exact List.mem_of_mem_erase hv0
        have hge := C.hmin (x :: NS U') ⟨List.nodup_cons.mpr ⟨fun h => wt.hU_S x wt.huU (List.mem_filter.mp h).1, wt.hSn.filter _⟩,
          atLeast_le_comps_exact C.hs (complL_nodup _) (adjB_iff C.G) (fun w => (mem_complL_iff _ w).symm)
            (atLeast_two_of_sep C.hs hU'ne (fun h => wt.hUV_disj v0 (by unfold U' at h; rw [ite_eq_left h2U] at h; exact List.mem_of_mem_erase h) hv0V)
              (fun h => by rcases List.mem_cons.mp h with h1 | h'; exact wt.hUV_disj x wt.huU (h1 ▸ hv0V); exact wt.hV_S v0 hv0V (List.mem_filter.mp h').1)
              (fun a ha' h => by rcases List.mem_cons.mp h with h1 | h'; rw [h1] at ha'; unfold U' at ha'; rw [ite_eq_left h2U] at ha'; exact List.Nodup.not_mem_erase wt.hUn ha'; exact wt.hU_S a (by unfold U' at ha'; rw [ite_eq_left h2U] at ha'; exact List.mem_of_mem_erase ha') (List.mem_filter.mp h').1)
              hb)⟩
        simp only [List.length_cons] at hge; omega
      have hNS_V' : C.k - 1 ≤ (NS V').length := by
        have hb : ∀ w ∈ bdy C.G V', w ∈ s :: NS V' := fun w hw => by
          obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff C.G V' w).mp hw
          have hyV : y ∈ wt.V := by unfold V' at hy; rw [ite_eq_left h2V] at hy; exact List.mem_of_mem_erase hy
          by_cases hws : w = s; · exact hws ▸ List.mem_cons_self
          · have hwS : w ∈ wt.S := by
              by_cases hwV : w ∈ wt.V
              · exact False.elim (hwn (by unfold V'; rw [ite_eq_left h2V]; exact (List.mem_erase_of_ne hws).mpr hwV))
              · rcases wt.hbdyV w ((mem_bdy_iff C.G wt.V w).mpr ⟨hwV, y, hyV, hyw⟩) with h1 | hS
                · exfalso; unfold V' at hy; rw [ite_eq_left h2V] at hy
                  exact List.Nodup.not_mem_erase wt.hVn ((wt.hUV_only_e w (h1 ▸ wt.huU) y hyV (C.hs.2 _ _ hyw)).2 ▸ hy)
                · exact hS
            exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨y, hy, (adjB_iff C.G w y).mpr (C.hs.2 _ _ hyw)⟩⟩)
        have hU'ne : U' ≠ [] := by unfold U'; rw [ite_eq_left h2U]; have := List.length_erase_of_mem wt.huU; intro h; rw [h] at this; simp at this; omega
        have hV'ne : V' ≠ [] := by unfold V'; rw [ite_eq_left h2V]; have := List.length_erase_of_mem wt.hvV; intro h; rw [h] at this; simp at this; omega
        obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil U' hU'ne
        have hu0U : u0 ∈ wt.U := by unfold U' at hu0; rw [ite_eq_left h2U] at hu0; exact List.mem_of_mem_erase hu0
        have hge := C.hmin (s :: NS V') ⟨List.nodup_cons.mpr ⟨fun h => wt.hV_S s wt.hvV (List.mem_filter.mp h).1, wt.hSn.filter _⟩,
          atLeast_le_comps_exact C.hs (complL_nodup _) (adjB_iff C.G) (fun w => (mem_complL_iff _ w).symm)
            (atLeast_two_of_sep C.hs hV'ne (fun h => wt.hUV_disj u0 hu0U (by unfold V' at h; rw [ite_eq_left h2V] at h; exact List.mem_of_mem_erase h))
              (fun h => by rcases List.mem_cons.mp h with h1 | h'; exact wt.hUV_disj s (h1 ▸ hu0U) wt.hvV; exact wt.hU_S u0 hu0U (List.mem_filter.mp h').1)
              (fun a ha' h => by rcases List.mem_cons.mp h with h1 | h'; rw [h1] at ha'; unfold V' at ha'; rw [ite_eq_left h2V] at ha'; exact List.Nodup.not_mem_erase wt.hVn ha'; exact wt.hV_S a (by unfold V' at ha'; rw [ite_eq_left h2V] at ha'; exact List.mem_of_mem_erase ha') (List.mem_filter.mp h').1)
              hb)⟩
        simp only [List.length_cons] at hge; omega
      have hNS_D : ∀ D ∈ wt.Ds, C.k ≤ (NS D).length := fun D hD => by
        have heq : (NS D).length = (bdy C.G D).length :=
          nodup_len_eq_of_iff (wt.hSn.filter (fun t => D.any (fun z => adjB C.G t z))) (bdy_nodup C.G D) (fun t => by
            simp only [NS, List.mem_filter, List.any_eq_true, adjB_iff, mem_bdy_iff]
            constructor
            · rintro ⟨htS, z, hzD, htz⟩; exact ⟨fun h => wt.hDs_S D hD t h htS, z, hzD, C.hs.2 _ _ htz⟩
            · rintro ⟨htD, z, hzD, hzt⟩; exact ⟨wt.hbdyD D hD t ((mem_bdy_iff C.G D t).mpr ⟨htD, z, hzD, hzt⟩), z, hzD, C.hs.2 _ _ hzt⟩)
        rw [heq]; exact cut_bdy_ge_k C.hs C.hmin (wt.hDs_ne D hD) (fun h => wt.hDs_U D hD x h wt.huU)
          (fun h => wt.hU_S x wt.huU (wt.hbdyD D hD x h))
      have hpw_d : allSets.Pairwise (fun C₁ C₂ => ∀ z ∈ C₁, z ∉ C₂) :=
        List.pairwise_cons.mpr ⟨fun E hE z hz1 hz2 => by
          have hzU : z ∈ wt.U := by unfold U' at hz1; rw [ite_eq_left h2U] at hz1; exact List.mem_of_mem_erase hz1
          rcases List.mem_cons.mp hE with rfl | hD
          · exact wt.hUV_disj z hzU (by unfold V' at hz2; rw [ite_eq_left h2V] at hz2; exact List.mem_of_mem_erase hz2)
          · exact wt.hDs_U E hD z hz2 hzU,
          List.pairwise_cons.mpr ⟨fun D hD z hz1 hz2 =>
            wt.hDs_V D hD z hz2 (by unfold V' at hz1; rw [ite_eq_left h2V] at hz1; exact List.mem_of_mem_erase hz1), wt.hDs_pw⟩⟩
      have hpw_e : allSets.Pairwise (fun C₁ C₂ => ∀ z ∈ C₁, ∀ w ∈ C₂, ¬ C.G z w) :=
        List.pairwise_cons.mpr ⟨fun E hE z hz1 w hw2 hzw => by
          have hzU : z ∈ wt.U := by unfold U' at hz1; rw [ite_eq_left h2U] at hz1; exact List.mem_of_mem_erase hz1
          rcases List.mem_cons.mp hE with rfl | hD
          · have hwV : w ∈ wt.V := by unfold V' at hw2; rw [ite_eq_left h2V] at hw2; exact List.mem_of_mem_erase hw2
            have he := (wt.hUV_only_e z hzU w hwV hzw).1
            unfold U' at hz1; rw [ite_eq_left h2U] at hz1; exact List.Nodup.not_mem_erase wt.hUn (he ▸ hz1)
          · exact wt.hDs_noE_U E hD w hw2 z hzU (C.hs.2 _ _ hzw),
          List.pairwise_cons.mpr ⟨fun D hD z hz1 w hw2 hzw =>
            wt.hDs_noE_V D hD w hw2 z (by unfold V' at hz1; rw [ite_eq_left h2V] at hz1; exact List.mem_of_mem_erase hz1) (C.hs.2 _ _ hzw), wt.hDs_noE_D⟩⟩
      have hsum_eq := sum_bdy_in_eq_sum_deg_to C.hs allSets wt.S
      have hsum_all_ge : 2 * (C.k - 1) + C.k * wt.Ds.length ≤ (allSets.map (fun E => (NS E).length)).sum := by
        have hDsum : C.k * wt.Ds.length ≤ (wt.Ds.map (fun D => (NS D).length)).sum := by
          calc C.k * wt.Ds.length = (wt.Ds.map (fun _ => C.k)).sum := (sum_map_const C.k).symm
            _ ≤ _ := sum_map_le _ _ hNS_D
        change ((U' :: V' :: wt.Ds).map _).sum ≥ _; simp only [List.map_cons, List.sum_cons]; omega
      let df : Fin n → Nat := fun t => 2 - (allSets.filter (fun E => E.any (fun z => adjB C.G t z))).length
      have hdef_sum : (wt.S.map df).sum + (allSets.map (fun E => (NS E).length)).sum = 2 * wt.S.length := by
        rw [hsum_eq, ← sum_map_add]
        have : wt.S.map (fun t => df t + (allSets.filter (fun E => E.any (fun z => adjB C.G t z))).length) = wt.S.map (fun _ => 2) :=
          List.map_congr_left (fun t _ => by have := claw_at_most_two_sets C.hcf allSets hpw_d hpw_e t; dsimp [df]; omega)
        rw [this, sum_map_const]
      have hdef_ge : C.p0 ≤ (wt.S.map df).sum := by
        have h1 := sum_map_le (xs := C.at_.A.erase x) (fun _ => 1) df hdef_Ax
        rw [sum_map_const, List.length_erase_of_mem hxA, ha] at h1
        have h2 := list_sum_ge_of_subset (C.at_.hAn.erase x) hAx_S df
        omega
      have := wt.hS_le; have := C.hp1
      rcases C.hk_par with hke | hke
      · have hp2 := C.hp_odd hke; omega
      · omega
    -- Pair witness on xs
    have hU1 : wt.U.length = 1 := Classical.byContradiction (fun h => hpair_cond (.inl (by have := List.length_pos_of_mem wt.huU; omega)))
    have hV1 : wt.V.length = 1 := Classical.byContradiction (fun h => hpair_cond (.inr (by have := List.length_pos_of_mem wt.hvV; omega)))
    obtain ⟨_, _, hpair, _, _⟩ := witness_pair C.hs C.hcf C.hp1 C.ht C.hmin C.hδ hxs wt hU1 hV1
    let W := pairW C.G x s
    let Q := W.filter (fun z => wt.Ds.all (fun D => !D.any (fun y => adjB C.G z y)))
    have hQ_ge : C.p0 ≤ Q.length := by
      have hsub : ∀ y ∈ C.at_.A.erase x, y ∈ Q := fun y hy => by
        have hyA := List.mem_of_mem_erase hy
        have hne : y ≠ x := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hAn hy
        have hyW : y ∈ W := (mem_pairW_iff C.G x s y).mpr
          ⟨.inl (hA_cliq x hxA y hyA hne.symm), hne, fun e => C.at_.hAT_disj y hyA (e ▸ hsT)⟩
        refine List.mem_filter.mpr ⟨hyW, List.all_eq_true.mpr (fun D hD => ?_)⟩
        cases hh : D.any (fun z => adjB C.G y z)
        · rfl
        · exfalso; rcases List.any_eq_true.mp hh with ⟨z, hzD, hyz⟩
          rcases (hcN_eq y hyA z).mp ((mem_cNbrs_iff C.G y z).mpr (.inr ((adjB_iff C.G y z).mp hyz))) with hzA | hzT
          · by_cases e : z = x
            · exact wt.hDs_U D hD x (e ▸ hzD) wt.huU
            · exact wt.hDs_noE_U D hD z hzD x wt.huU (C.hs.2 _ _ (hA_cliq x hxA z hzA (Ne.symm e)))
          · by_cases e : z = s
            · exact wt.hDs_V D hD s (e ▸ hzD) wt.hvV
            · exact wt.hDs_noE_U D hD z hzD x wt.huU (C.hs.2 _ _ (hAT_all x hxA z hzT))
      have hle := nodup_len_le_of_subset (C.at_.hAn.erase x) hsub
      rw [List.length_erase_of_mem hxA, ha] at hle; omega
    have hNB_pos : 1 ≤ (nbrsIn C.G s C.at_.B).length := by
      obtain ⟨_, b, hbB, hbs⟩ := (mem_bdy_iff C.G C.at_.B s).mp ((C.at_.hbdyB s).mpr hsT)
      exact List.length_pos_of_mem ((mem_nbrsIn_iff C.G s C.at_.B b).mpr ⟨hbB, C.hs.2 _ _ hbs⟩)
    have hW_ge : C.p0 + (C.k - 1) + (nbrsIn C.G s C.at_.B).length ≤ W.length := by
      let L1 := C.at_.A.erase x
      let L2 := C.at_.T.erase s
      let L3 := nbrsIn C.G s C.at_.B
      have hnd : (L1 ++ (L2 ++ L3)).Nodup := List.nodup_append.mpr ⟨C.at_.hAn.erase x,
        List.nodup_append.mpr ⟨C.at_.hTcut.1.erase s, nbrsIn_nodup C.G s C.at_.B, fun z hz w hw e => by
          subst e; exact C.at_.hBT_disj z ((mem_nbrsIn_iff C.G s C.at_.B z).mp hw).1 (List.mem_of_mem_erase hz)⟩,
        fun z hz w hw e => by
          subst e; rcases List.mem_append.mp hw with h1 | h2
          · exact C.at_.hAT_disj z (List.mem_of_mem_erase hz) (List.mem_of_mem_erase h1)
          · exact C.at_.hAB_disj z (List.mem_of_mem_erase hz) ((mem_nbrsIn_iff C.G s C.at_.B z).mp h2).1⟩
      have hsub : ∀ z ∈ L1 ++ (L2 ++ L3), z ∈ W := fun z hz => by
        rcases List.mem_append.mp hz with h1 | h2
        · have hzA := List.mem_of_mem_erase h1
          have hne : z ≠ x := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hAn h1
          exact (mem_pairW_iff C.G x s z).mpr ⟨.inl (hA_cliq x hxA z hzA hne.symm), hne, fun e => C.at_.hAT_disj z hzA (e ▸ hsT)⟩
        · rcases List.mem_append.mp h2 with h21 | h22
          · have hzT := List.mem_of_mem_erase h21
            have hne : z ≠ s := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hTcut.1 h21
            exact (mem_pairW_iff C.G x s z).mpr ⟨.inl (hAT_all x hxA z hzT), fun e => C.at_.hAT_disj x hxA (e ▸ hzT), hne⟩
          · obtain ⟨hzB, hsz⟩ := (mem_nbrsIn_iff C.G s C.at_.B z).mp h22
            exact (mem_pairW_iff C.G x s z).mpr ⟨.inr hsz, fun e => C.at_.hAB_disj x hxA (e ▸ hzB), fun e => C.at_.hBT_disj z hzB (e ▸ hsT)⟩
      have hle := nodup_len_le_of_subset hnd hsub
      rw [List.length_append, List.length_append, List.length_erase_of_mem hxA, ha, List.length_erase_of_mem hsT, C.at_.hTlen] at hle
      change C.p0 + 1 - 1 + (C.k - 1 + (nbrsIn C.G s C.at_.B).length) ≤ W.length at hle
      omega
    have hNB_eq1 : (nbrsIn C.G s C.at_.B).length = 1 := by
      have := C.hk4; change W.length + Q.length + _ ≤ C.k + 2 * C.p0 at hpair; omega
    have hsub_s : ∀ w ∈ nbrs C.G s, w ∈ C.at_.A ++ (nbrsIn C.G s C.at_.B ++ nbrsIn C.G s C.at_.T) := fun w hw => by
      have hsw := (mem_nbrs_iff C.G s w).mp hw
      rcases C.at_.hcov w with hA | hB | hT
      · exact List.mem_append.mpr (.inl hA)
      · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl ((mem_nbrsIn_iff C.G s C.at_.B w).mpr ⟨hB, hsw⟩))))
      · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr ((mem_nbrsIn_iff C.G s C.at_.T w).mpr ⟨hT, hsw⟩))))
    have hle := nodup_len_le_of_subset (nbrs_nodup C.G s) hsub_s
    rw [List.length_append, List.length_append, ha, hNB_eq1] at hle
    have := C.nbrs_ge s; omega
  -- Pick an edge s s' inside G[T] (exists since k - 2 >= 2)
  obtain ⟨s, hsT⟩ : ∃ s, s ∈ C.at_.T := by
    have : C.at_.T ≠ [] := fun h => by have := C.at_.hTlen; rw [h] at this; simp at this; have := C.hk4; omega
    exact List.exists_mem_of_ne_nil C.at_.T this
  have hNT_pos : 0 < (nbrsIn C.G s C.at_.T).length := by have := hT_deg s hsT; have := C.hk4; omega
  obtain ⟨s', hs'm⟩ := List.exists_mem_of_ne_nil (nbrsIn C.G s C.at_.T) (fun h => by rw [h] at hNT_pos; simp at hNT_pos)
  obtain ⟨hs'T, hss'⟩ := (mem_nbrsIn_iff C.G s C.at_.T s').mp hs'm
  have hne_ss' : s ≠ s' := fun e => C.hs.1 s (e ▸ hss')
  have wt := C.get_wit hss'
  have hA_in_S : ∀ y ∈ C.at_.A, y ∈ wt.S := fun y hy =>
    mem_S_of_common C.hs wt (C.hs.2 _ _ (hAT_all y hy s hsT)) (C.hs.2 _ _ (hAT_all y hy s' hs'T))
  have hT_cov : ∀ t ∈ (C.at_.T.erase s).erase s', C.G s t ∨ C.G s' t := fun t ht => by
    have ht_ns' : t ≠ s' := fun e => by subst e; exact List.Nodup.not_mem_erase (C.at_.hTcut.1.erase s) ht
    have ht' := List.mem_of_mem_erase ht
    have ht_ns : t ≠ s := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hTcut.1 ht'
    have htT := List.mem_of_mem_erase ht'
    exact Classical.byContradiction (fun hno => by
      have hsub : ∀ w ∈ nbrsIn C.G t C.at_.T, w ∈ ((C.at_.T.erase s).erase s').erase t := fun w hw => by
        obtain ⟨hwT, htw⟩ := (mem_nbrsIn_iff C.G t C.at_.T w).mp hw
        have h1 : w ≠ t := fun e => C.hs.1 t (e ▸ htw)
        have h2 : w ≠ s' := fun e => hno (.inr (C.hs.2 _ _ (e ▸ htw)))
        have h3 : w ≠ s := fun e => hno (.inl (C.hs.2 _ _ (e ▸ htw)))
        exact (List.mem_erase_of_ne h1).mpr ((List.mem_erase_of_ne h2).mpr ((List.mem_erase_of_ne h3).mpr hwT))
      have hle := nodup_len_le_of_subset (nbrsIn_nodup C.G t C.at_.T) hsub
      have hsm' : s' ∈ C.at_.T.erase s := (List.mem_erase_of_ne hne_ss'.symm).mpr hs'T
      rw [List.length_erase_of_mem ht, List.length_erase_of_mem hsm', List.length_erase_of_mem hsT, C.at_.hTlen] at hle
      have := hT_deg t htT; have := C.hk4; omega)
  have hT_no_D : ∀ D ∈ wt.Ds, ∀ t ∈ C.at_.T, t ∉ D := fun D hD t htT htD => by
    by_cases hts : t = s
    · exact wt.hDs_U D hD s (hts ▸ htD) wt.huU
    · by_cases hts' : t = s'
      · exact wt.hDs_V D hD s' (hts' ▸ htD) wt.hvV
      · have htm : t ∈ (C.at_.T.erase s).erase s' :=
          (List.mem_erase_of_ne hts').mpr ((List.mem_erase_of_ne hts).mpr htT)
        rcases hT_cov t htm with hst | hs't
        · exact wt.hDs_noE_U D hD t htD s wt.huU (C.hs.2 _ _ hst)
        · exact wt.hDs_noE_V D hD t htD s' wt.hvV (C.hs.2 _ _ hs't)
  have hA_no_D : ∀ D ∈ wt.Ds, ∀ a ∈ C.at_.A, a ∉ D := fun D hD a haA haD =>
    wt.hDs_noE_U D hD a haD s wt.huU (hAT_all a haA s hsT)
  -- Exclude type (i) on s s'
  have hpair_cond : ¬ (2 ≤ wt.U.length ∨ 2 ≤ wt.V.length) := fun hmax => by
    obtain ⟨h2U, h2V, _, _⟩ := witness_type_i C.hs C.hcf C.hk_par C.hp_odd C.hp1 C.hmin C.hδ hss' wt hmax
    let U' := if 2 ≤ wt.U.length then wt.U.erase s else wt.U
    let V' := if 2 ≤ wt.V.length then wt.V.erase s' else wt.V
    let allSets := U' :: V' :: wt.Ds
    have hno_D : ∀ a ∈ C.at_.A, ∀ D ∈ wt.Ds, D.any (fun z => adjB C.G a z) = false := fun a haA D hD => by
      cases hh : D.any (fun z => adjB C.G a z)
      · rfl
      · exfalso; rcases List.any_eq_true.mp hh with ⟨z, hzD, haz⟩
        rcases (hcN_eq a haA z).mp ((mem_cNbrs_iff C.G a z).mpr (.inr ((adjB_iff C.G a z).mp haz))) with hzA | hzT
        · exact hA_no_D D hD z hzA hzD
        · exact hT_no_D D hD z hzT hzD
    have hno_both : ¬ (∃ y1 ∈ U', y1 ∈ C.at_.T ∧ ∃ y2 ∈ V', y2 ∈ C.at_.T) := by
      rintro ⟨y1, hy1U', hy1T, y2, hy2V', hy2T⟩
      have hy1U : y1 ∈ wt.U := by unfold U' at hy1U'; rw [ite_eq_left h2U] at hy1U'; exact List.mem_of_mem_erase hy1U'
      have hy2V : y2 ∈ wt.V := by unfold V' at hy2V'; rw [ite_eq_left h2V] at hy2V'; exact List.mem_of_mem_erase hy2V'
      have hy1_ns : y1 ≠ s := fun e => by subst e; unfold U' at hy1U'; rw [ite_eq_left h2U] at hy1U'; exact List.Nodup.not_mem_erase wt.hUn hy1U'
      have hy2_ns' : y2 ≠ s' := fun e => by subst e; unfold V' at hy2V'; rw [ite_eq_left h2V] at hy2V'; exact List.Nodup.not_mem_erase wt.hVn hy2V'
      have hna1 : ¬ C.G y1 s' := fun h => hy1_ns (wt.hUV_only_e y1 hy1U s' wt.hvV h).1
      have hna2 : ¬ C.G y1 y2 := fun h => hy1_ns (wt.hUV_only_e y1 hy1U y2 hy2V h).1
      have hny12 : y1 ≠ y2 := fun e => wt.hUV_disj y1 hy1U (e ▸ hy2V)
      have hny1s' : y1 ≠ s' := fun e => wt.hUV_disj s' (e ▸ hy1U) wt.hvV
      have hsub : ∀ w ∈ nbrsIn C.G y1 C.at_.T, w ∈ ((C.at_.T.erase y1).erase s').erase y2 := fun w hw => by
        obtain ⟨hwT, h1w⟩ := (mem_nbrsIn_iff C.G y1 C.at_.T w).mp hw
        exact (List.mem_erase_of_ne (fun (e : w = y2) => hna2 (e ▸ h1w))).mpr
          ((List.mem_erase_of_ne (fun (e : w = s') => hna1 (e ▸ h1w))).mpr
            ((List.mem_erase_of_ne (fun (e : w = y1) => C.hs.1 y1 (e ▸ h1w))).mpr hwT))
      have hle := nodup_len_le_of_subset (nbrsIn_nodup C.G y1 C.at_.T) hsub
      have hsm1 : s' ∈ C.at_.T.erase y1 := (List.mem_erase_of_ne hny1s'.symm).mpr hs'T
      have hsm2 : y2 ∈ (C.at_.T.erase y1).erase s' := (List.mem_erase_of_ne hy2_ns').mpr ((List.mem_erase_of_ne hny12.symm).mpr hy2T)
      rw [List.length_erase_of_mem hsm2, List.length_erase_of_mem hsm1, List.length_erase_of_mem hy1T, C.at_.hTlen] at hle
      have := hT_deg y1 hy1T; have := C.hk4; omega
    have hU'_in_T : ∀ z ∈ U', ∀ a ∈ C.at_.A, C.G a z → z ∈ C.at_.T := fun z hzU' a haA haz => by
      rcases (hcN_eq a haA z).mp ((mem_cNbrs_iff C.G a z).mpr (.inr haz)) with hzA | hzT
      · exact False.elim (wt.hU_S z (by unfold U' at hzU'; rw [ite_eq_left h2U] at hzU'; exact List.mem_of_mem_erase hzU') (hA_in_S z hzA))
      · exact hzT
    have hV'_in_T : ∀ z ∈ V', ∀ a ∈ C.at_.A, C.G a z → z ∈ C.at_.T := fun z hzV' a haA haz => by
      rcases (hcN_eq a haA z).mp ((mem_cNbrs_iff C.G a z).mpr (.inr haz)) with hzA | hzT
      · exact False.elim (wt.hV_S z (by unfold V' at hzV'; rw [ite_eq_left h2V] at hzV'; exact List.mem_of_mem_erase hzV') (hA_in_S z hzA))
      · exact hzT
    have hdef_A : ∀ a ∈ C.at_.A, 1 ≤ 2 - (allSets.filter (fun E => E.any (fun z => adjB C.G a z))).length := fun a haA => by
      have hle1 : (allSets.filter (fun E => E.any (fun z => adjB C.G a z))).length ≤ 1 := by
        change ((U' :: V' :: wt.Ds).filter _).length ≤ 1
        have hDnil : wt.Ds.filter (fun E => E.any (fun z => adjB C.G a z)) = [] :=
          List.filter_eq_nil_iff.mpr (fun D hD => by simp [hno_D a haA D hD])
        rw [List.filter_cons, List.filter_cons, hDnil]
        by_cases h1 : U'.any (fun z => adjB C.G a z) = true
        · have h2f : V'.any (fun z => adjB C.G a z) = false := by
            cases hh : V'.any (fun z => adjB C.G a z); · rfl
            · exfalso
              rcases List.any_eq_true.mp h1 with ⟨y1, hy1, ha1⟩
              rcases List.any_eq_true.mp hh with ⟨y2, hy2, ha2⟩
              exact hno_both ⟨y1, hy1, hU'_in_T y1 hy1 a haA ((adjB_iff C.G a y1).mp ha1),
                y2, hy2, hV'_in_T y2 hy2 a haA ((adjB_iff C.G a y2).mp ha2)⟩
          simp [h1, h2f]
        · have h1f : U'.any (fun z => adjB C.G a z) = false := by
            cases h : U'.any (fun z => adjB C.G a z)
            · rfl
            · exact False.elim (h1 h)
          rw [h1f]; by_cases h2 : V'.any (fun z => adjB C.G a z) = true <;> simp [h2]
      omega
    let NS (E : List (Fin n)) := wt.S.filter (fun t => E.any (fun z => adjB C.G t z))
    have hU'ne : U' ≠ [] := by unfold U'; rw [ite_eq_left h2U]; have := List.length_erase_of_mem wt.huU; intro h; rw [h] at this; simp at this; omega
    have hV'ne : V' ≠ [] := by unfold V'; rw [ite_eq_left h2V]; have := List.length_erase_of_mem wt.hvV; intro h; rw [h] at this; simp at this; omega
    have hNS_U' : C.k - 1 ≤ (NS U').length := by
      obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil V' hV'ne
      have hv0V : v0 ∈ wt.V := by unfold V' at hv0; rw [ite_eq_left h2V] at hv0; exact List.mem_of_mem_erase hv0
      have hb : ∀ w ∈ bdy C.G U', w ∈ s :: NS U' := fun w hw => by
        obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff C.G U' w).mp hw
        have hyU : y ∈ wt.U := by unfold U' at hy; rw [ite_eq_left h2U] at hy; exact List.mem_of_mem_erase hy
        by_cases hws : w = s; · exact hws ▸ List.mem_cons_self
        · have hwS : w ∈ wt.S := by
            by_cases hwU : w ∈ wt.U
            · exact False.elim (hwn (by unfold U'; rw [ite_eq_left h2U]; exact (List.mem_erase_of_ne hws).mpr hwU))
            · rcases wt.hbdyU w ((mem_bdy_iff C.G wt.U w).mpr ⟨hwU, y, hyU, hyw⟩) with h1 | hS
              · exfalso; unfold U' at hy; rw [ite_eq_left h2U] at hy
                exact List.Nodup.not_mem_erase wt.hUn ((wt.hUV_only_e y hyU w (h1 ▸ wt.hvV) hyw).1 ▸ hy)
              · exact hS
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨y, hy, (adjB_iff C.G w y).mpr (C.hs.2 _ _ hyw)⟩⟩)
      have hge := C.hmin (s :: NS U') ⟨List.nodup_cons.mpr ⟨fun h => wt.hU_S s wt.huU (List.mem_filter.mp h).1, wt.hSn.filter _⟩,
        atLeast_le_comps_exact C.hs (complL_nodup _) (adjB_iff C.G) (fun w => (mem_complL_iff _ w).symm)
          (atLeast_two_of_sep C.hs hU'ne (fun h => wt.hUV_disj v0 (by unfold U' at h; rw [ite_eq_left h2U] at h; exact List.mem_of_mem_erase h) hv0V)
            (fun h => by rcases List.mem_cons.mp h with h1 | h'; exact wt.hUV_disj s wt.huU (h1 ▸ hv0V); exact wt.hV_S v0 hv0V (List.mem_filter.mp h').1)
            (fun a ha' h => by rcases List.mem_cons.mp h with h1 | h'; rw [h1] at ha'; unfold U' at ha'; rw [ite_eq_left h2U] at ha'; exact List.Nodup.not_mem_erase wt.hUn ha'; exact wt.hU_S a (by unfold U' at ha'; rw [ite_eq_left h2U] at ha'; exact List.mem_of_mem_erase ha') (List.mem_filter.mp h').1)
            hb)⟩
      simp only [List.length_cons] at hge; omega
    have hNS_V' : C.k - 1 ≤ (NS V').length := by
      obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil U' hU'ne
      have hu0U : u0 ∈ wt.U := by unfold U' at hu0; rw [ite_eq_left h2U] at hu0; exact List.mem_of_mem_erase hu0
      have hb : ∀ w ∈ bdy C.G V', w ∈ s' :: NS V' := fun w hw => by
        obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff C.G V' w).mp hw
        have hyV : y ∈ wt.V := by unfold V' at hy; rw [ite_eq_left h2V] at hy; exact List.mem_of_mem_erase hy
        by_cases hws' : w = s'; · exact hws' ▸ List.mem_cons_self
        · have hwS : w ∈ wt.S := by
            by_cases hwV : w ∈ wt.V
            · exact False.elim (hwn (by unfold V'; rw [ite_eq_left h2V]; exact (List.mem_erase_of_ne hws').mpr hwV))
            · rcases wt.hbdyV w ((mem_bdy_iff C.G wt.V w).mpr ⟨hwV, y, hyV, hyw⟩) with h1 | hS
              · exfalso; unfold V' at hy; rw [ite_eq_left h2V] at hy
                exact List.Nodup.not_mem_erase wt.hVn ((wt.hUV_only_e w (h1 ▸ wt.huU) y hyV (C.hs.2 _ _ hyw)).2 ▸ hy)
              · exact hS
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨y, hy, (adjB_iff C.G w y).mpr (C.hs.2 _ _ hyw)⟩⟩)
      have hge := C.hmin (s' :: NS V') ⟨List.nodup_cons.mpr ⟨fun h => wt.hV_S s' wt.hvV (List.mem_filter.mp h).1, wt.hSn.filter _⟩,
        atLeast_le_comps_exact C.hs (complL_nodup _) (adjB_iff C.G) (fun w => (mem_complL_iff _ w).symm)
          (atLeast_two_of_sep C.hs hV'ne (fun h => wt.hUV_disj u0 hu0U (by unfold V' at h; rw [ite_eq_left h2V] at h; exact List.mem_of_mem_erase h))
            (fun h => by rcases List.mem_cons.mp h with h1 | h'; exact wt.hUV_disj s' (h1 ▸ hu0U) wt.hvV; exact wt.hU_S u0 hu0U (List.mem_filter.mp h').1)
            (fun a ha' h => by rcases List.mem_cons.mp h with h1 | h'; rw [h1] at ha'; unfold V' at ha'; rw [ite_eq_left h2V] at ha'; exact List.Nodup.not_mem_erase wt.hVn ha'; exact wt.hV_S a (by unfold V' at ha'; rw [ite_eq_left h2V] at ha'; exact List.mem_of_mem_erase ha') (List.mem_filter.mp h').1)
            hb)⟩
      simp only [List.length_cons] at hge; omega
    have hNS_D : ∀ D ∈ wt.Ds, C.k ≤ (NS D).length := fun D hD => by
      have heq : (NS D).length = (bdy C.G D).length :=
        nodup_len_eq_of_iff (wt.hSn.filter (fun t => D.any (fun z => adjB C.G t z))) (bdy_nodup C.G D) (fun t => by
          simp only [NS, List.mem_filter, List.any_eq_true, adjB_iff, mem_bdy_iff]
          constructor
          · rintro ⟨htS, z, hzD, htz⟩; exact ⟨fun h => wt.hDs_S D hD t h htS, z, hzD, C.hs.2 _ _ htz⟩
          · rintro ⟨htD, z, hzD, hzt⟩; exact ⟨wt.hbdyD D hD t ((mem_bdy_iff C.G D t).mpr ⟨htD, z, hzD, hzt⟩), z, hzD, C.hs.2 _ _ hzt⟩)
      rw [heq]; exact cut_bdy_ge_k C.hs C.hmin (wt.hDs_ne D hD) (fun h => wt.hDs_U D hD s h wt.huU)
        (fun h => wt.hU_S s wt.huU (wt.hbdyD D hD s h))
    have hpw_d : allSets.Pairwise (fun C₁ C₂ => ∀ z ∈ C₁, z ∉ C₂) :=
      List.pairwise_cons.mpr ⟨fun E hE z hz1 hz2 => by
        have hzU : z ∈ wt.U := by unfold U' at hz1; rw [ite_eq_left h2U] at hz1; exact List.mem_of_mem_erase hz1
        rcases List.mem_cons.mp hE with rfl | hD
        · exact wt.hUV_disj z hzU (by unfold V' at hz2; rw [ite_eq_left h2V] at hz2; exact List.mem_of_mem_erase hz2)
        · exact wt.hDs_U E hD z hz2 hzU,
        List.pairwise_cons.mpr ⟨fun D hD z hz1 hz2 =>
          wt.hDs_V D hD z hz2 (by unfold V' at hz1; rw [ite_eq_left h2V] at hz1; exact List.mem_of_mem_erase hz1), wt.hDs_pw⟩⟩
    have hpw_e : allSets.Pairwise (fun C₁ C₂ => ∀ z ∈ C₁, ∀ w ∈ C₂, ¬ C.G z w) :=
      List.pairwise_cons.mpr ⟨fun E hE z hz1 w hw2 hzw => by
        have hzU : z ∈ wt.U := by unfold U' at hz1; rw [ite_eq_left h2U] at hz1; exact List.mem_of_mem_erase hz1
        rcases List.mem_cons.mp hE with rfl | hD
        · have hwV : w ∈ wt.V := by unfold V' at hw2; rw [ite_eq_left h2V] at hw2; exact List.mem_of_mem_erase hw2
          have he := (wt.hUV_only_e z hzU w hwV hzw).1
          unfold U' at hz1; rw [ite_eq_left h2U] at hz1; exact List.Nodup.not_mem_erase wt.hUn (he ▸ hz1)
        · exact wt.hDs_noE_U E hD w hw2 z hzU (C.hs.2 _ _ hzw),
        List.pairwise_cons.mpr ⟨fun D hD z hz1 w hw2 hzw =>
          wt.hDs_noE_V D hD w hw2 z (by unfold V' at hz1; rw [ite_eq_left h2V] at hz1; exact List.mem_of_mem_erase hz1) (C.hs.2 _ _ hzw), wt.hDs_noE_D⟩⟩
    have hsum_eq := sum_bdy_in_eq_sum_deg_to C.hs allSets wt.S
    have hsum_all_ge : 2 * (C.k - 1) + C.k * wt.Ds.length ≤ (allSets.map (fun E => (NS E).length)).sum := by
      have hDsum : C.k * wt.Ds.length ≤ (wt.Ds.map (fun D => (NS D).length)).sum := by
        calc C.k * wt.Ds.length = (wt.Ds.map (fun _ => C.k)).sum := (sum_map_const C.k).symm
          _ ≤ _ := sum_map_le _ _ hNS_D
      change ((U' :: V' :: wt.Ds).map _).sum ≥ _; simp only [List.map_cons, List.sum_cons]; omega
    let df : Fin n → Nat := fun t => 2 - (allSets.filter (fun E => E.any (fun z => adjB C.G t z))).length
    have hdef_sum : (wt.S.map df).sum + (allSets.map (fun E => (NS E).length)).sum = 2 * wt.S.length := by
      rw [hsum_eq, ← sum_map_add]
      have : wt.S.map (fun t => df t + (allSets.filter (fun E => E.any (fun z => adjB C.G t z))).length) = wt.S.map (fun _ => 2) :=
        List.map_congr_left (fun t _ => by have := claw_at_most_two_sets C.hcf allSets hpw_d hpw_e t; dsimp [df]; omega)
      rw [this, sum_map_const]
    have hdef_ge : C.p0 + 1 ≤ (wt.S.map df).sum := by
      have h1 := sum_map_le (xs := C.at_.A) (fun _ => 1) df hdef_A
      rw [sum_map_const, ha] at h1
      have h2 := list_sum_ge_of_subset C.at_.hAn hA_in_S df
      omega
    have := wt.hS_le; have := C.hp1; have := C.hk_par
    omega
  -- Pair witness on s s'
  have hU1 : wt.U.length = 1 := Classical.byContradiction (fun h => hpair_cond (.inl (by have := List.length_pos_of_mem wt.huU; omega)))
  have hV1 : wt.V.length = 1 := Classical.byContradiction (fun h => hpair_cond (.inr (by have := List.length_pos_of_mem wt.hvV; omega)))
  obtain ⟨_, _, hpair, _, _⟩ := witness_pair C.hs C.hcf C.hp1 C.ht C.hmin C.hδ hss' wt hU1 hV1
  let W := pairW C.G s s'
  let Q := W.filter (fun z => wt.Ds.all (fun D => !D.any (fun y => adjB C.G z y)))
  have hQ_ge : C.p0 + 1 ≤ Q.length := by
    have hsub : ∀ a ∈ C.at_.A, a ∈ Q := fun a haA => by
      have haW : a ∈ W := (mem_pairW_iff C.G s s' a).mpr
        ⟨.inl (C.hs.2 _ _ (hAT_all a haA s hsT)), fun e => C.at_.hAT_disj a haA (e ▸ hsT), fun e => C.at_.hAT_disj a haA (e ▸ hs'T)⟩
      refine List.mem_filter.mpr ⟨haW, List.all_eq_true.mpr (fun D hD => ?_)⟩
      cases hh : D.any (fun z => adjB C.G a z)
      · rfl
      · exfalso; rcases List.any_eq_true.mp hh with ⟨z, hzD, haz⟩
        rcases (hcN_eq a haA z).mp ((mem_cNbrs_iff C.G a z).mpr (.inr ((adjB_iff C.G a z).mp haz))) with hzA | hzT
        · exact hA_no_D D hD z hzA hzD
        · exact hT_no_D D hD z hzT hzD
    have hle := nodup_len_le_of_subset C.at_.hAn hsub
    change C.p0 + 1 ≤ Q.length; omega
  have hNB_pos : 1 ≤ (nbrsIn C.G s C.at_.B).length := by
    obtain ⟨_, b, hbB, hbs⟩ := (mem_bdy_iff C.G C.at_.B s).mp ((C.at_.hbdyB s).mpr hsT)
    exact List.length_pos_of_mem ((mem_nbrsIn_iff C.G s C.at_.B b).mpr ⟨hbB, C.hs.2 _ _ hbs⟩)
  have hW_ge : C.k + C.p0 ≤ W.length := by
    let L1 := C.at_.A
    let L2 := (C.at_.T.erase s).erase s'
    let L3 := nbrsIn C.G s C.at_.B
    have hnd : (L1 ++ (L2 ++ L3)).Nodup := List.nodup_append.mpr ⟨C.at_.hAn,
      List.nodup_append.mpr ⟨(C.at_.hTcut.1.erase s).erase s', nbrsIn_nodup C.G s C.at_.B, fun z hz w hw e => by
        subst e; exact C.at_.hBT_disj z ((mem_nbrsIn_iff C.G s C.at_.B z).mp hw).1 (List.mem_of_mem_erase (List.mem_of_mem_erase hz))⟩,
      fun z hz w hw e => by
        subst e; rcases List.mem_append.mp hw with h1 | h2
        · exact C.at_.hAT_disj z hz (List.mem_of_mem_erase (List.mem_of_mem_erase h1))
        · exact C.at_.hAB_disj z hz ((mem_nbrsIn_iff C.G s C.at_.B z).mp h2).1⟩
    have hsub : ∀ z ∈ L1 ++ (L2 ++ L3), z ∈ W := fun z hz => by
      rcases List.mem_append.mp hz with h1 | h2
      · exact (mem_pairW_iff C.G s s' z).mpr ⟨.inl (C.hs.2 _ _ (hAT_all z h1 s hsT)),
          fun e => C.at_.hAT_disj z h1 (e ▸ hsT), fun e => C.at_.hAT_disj z h1 (e ▸ hs'T)⟩
      · rcases List.mem_append.mp h2 with h21 | h22
        · have hzs' : z ≠ s' := fun e => by subst e; exact List.Nodup.not_mem_erase (C.at_.hTcut.1.erase s) h21
          have hzs : z ≠ s := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hTcut.1 (List.mem_of_mem_erase h21)
          exact (mem_pairW_iff C.G s s' z).mpr ⟨hT_cov z h21, hzs, hzs'⟩
        · obtain ⟨hzB, hsz⟩ := (mem_nbrsIn_iff C.G s C.at_.B z).mp h22
          exact (mem_pairW_iff C.G s s' z).mpr ⟨.inl hsz, fun e => C.at_.hBT_disj z hzB (e ▸ hsT), fun e => C.at_.hBT_disj z hzB (e ▸ hs'T)⟩
    have hle := nodup_len_le_of_subset hnd hsub
    have hsm' : s' ∈ C.at_.T.erase s := (List.mem_erase_of_ne hne_ss'.symm).mpr hs'T
    rw [List.length_append, List.length_append, ha, List.length_erase_of_mem hsm', List.length_erase_of_mem hsT, C.at_.hTlen] at hle
    change C.p0 + 1 + (C.k - 1 - 1 + (nbrsIn C.G s C.at_.B).length) ≤ W.length at hle
    have := C.hk4; omega
  change W.length + Q.length + _ ≤ C.k + 2 * C.p0 at hpair
  omega

/-- Section 4b: `|A| >= p0 + 2` and no vertex of `A` is marked. -/
private theorem a_ge_p2 (C : Ctx n) : C.p0 + 2 ≤ C.at_.A.length := by
  have hge := C.atom_ge
  exact Classical.byContradiction (fun hlt => exclude_a_eq_p1 C (by omega))

private theorem A_unmarked (C : Ctx n) : ∀ x ∈ C.at_.A, ¬ Marked C.G C.k x := by
  have ha := a_ge_p2 C
  have hbig : C.k < 2 * C.at_.A.length := by rcases C.hk_par with h | h <;> omega
  exact atom_no_marked C.hs C.hcf (by have := C.hk4; omega) C.hmin C.at_ hbig

private def IsWalk (G : Rel n) (A : List (Fin n)) : Nat → Fin n → Fin n → Prop
  | 0, x, y => x ∈ A ∧ x = y
  | m + 1, x, y => x ∈ A ∧ ∃ z, G x z ∧ IsWalk G A m z y

private theorem isWalk_append_edge {G : Rel n} {A : List (Fin n)} {m : Nat} {x y z : Fin n}
    (hw : IsWalk G A m x y) (hyz : G y z) (hzA : z ∈ A) : IsWalk G A (m + 1) x z := by
  induction m generalizing x with
  | zero =>
    obtain ⟨hxA, rfl⟩ := hw
    exact ⟨hxA, z, hyz, hzA, rfl⟩
  | succ m ih =>
    obtain ⟨hxA, w, hxw, hwr⟩ := hw
    exact ⟨hxA, w, hxw, ih hwr⟩

private theorem walk_end_A {G : Rel n} {A : List (Fin n)} {m : Nat} {x y : Fin n}
    (hw : IsWalk G A m x y) : y ∈ A := by
  induction m generalizing x with
  | zero => exact hw.2 ▸ hw.1
  | succ _ ih => exact ih hw.2.choose_spec.2

private theorem walk_start_A {G : Rel n} {A : List (Fin n)} {m : Nat} {x y : Fin n}
    (hw : IsWalk G A m x y) : x ∈ A := by
  cases m with
  | zero => exact hw.1
  | succ _ => exact hw.1

private theorem reach_to_walk {G : Rel n} {A T : List (Fin n)}
    (hbdy : ∀ w, w ∈ bdy G A ↔ w ∈ T) {a b : Fin n}
    (hr : Reach G T a b) (haA : a ∈ A) : ∃ m, IsWalk G A m a b := by
  induction hr with
  | refl _ => exact ⟨0, haA, rfl⟩
  | @step u v _ huv hvT ih =>
    obtain ⟨m, hm⟩ := ih
    have huA : u ∈ A := walk_end_A hm
    have hvA : v ∈ A := Classical.byContradiction (fun hvn =>
      hvT ((hbdy v).mp ((mem_bdy_iff G A v).mpr ⟨hvn, u, huA, huv⟩)))
    exact ⟨m + 1, isWalk_append_edge hm huv hvA⟩

/-- Every edge incident to `A` has a pair witness, meets `A` in `W`, and satisfies eq:edge4. -/
private theorem pair_of_inc (C : Ctx n) {x y : Fin n} (hxA : x ∈ C.at_.A) (hxy : C.G x y) :
    ∃ wt : EdgeWitness C.G C.k C.p0 x y, wt.U.length = 1 ∧ wt.V.length = 1 ∧
      (pairW C.G x y).length ≤ C.k + 2 * C.p0 - 1 := by
  have wt := C.get_wit hxy
  have hno_t1 : ¬ (2 ≤ wt.U.length ∨ 2 ≤ wt.V.length) := fun hmax => by
    obtain ⟨_, _, hmk_uv, hmk_S⟩ := witness_type_i C.hs C.hcf C.hk_par C.hp_odd C.hp1 C.hmin C.hδ hxy wt hmax
    rcases C.at_.hcov y with hyA | hyB | hyT
    · rcases hmk_uv with h | h
      · exact A_unmarked C x hxA h
      · exact A_unmarked C y hyA h
    · exact C.at_.hAB_noE x hxA y hyB hxy
    · have hge2 := C.T_nbrs_ge2 hyT
      have hne_ex : ∃ x' ∈ nbrsIn C.G y C.at_.A, x' ≠ x := by
        cases h : nbrsIn C.G y C.at_.A with
        | nil => rw [h] at hge2; simp at hge2
        | cons a r =>
          cases r with
          | nil => rw [h] at hge2; simp at hge2
          | cons b _ =>
            by_cases hax : a = x
            · have hnd := nbrsIn_nodup C.G y C.at_.A; rw [h] at hnd
              exact ⟨b, by simp, fun hbx => (List.nodup_cons.mp hnd).1 (by simp [hbx.trans hax.symm])⟩
            · exact ⟨a, by simp, hax⟩
      obtain ⟨x', hx'm, hne'⟩ := hne_ex
      obtain ⟨hx'A, hyx'⟩ := (mem_nbrsIn_iff C.G y C.at_.A x').mp hx'm
      have hxx' := C.T_clique hyT x ((mem_nbrsIn_iff C.G y C.at_.A x).mpr ⟨hxA, C.hs.2 _ _ hxy⟩) x' hx'm hne'.symm
      exact A_unmarked C x' hx'A (hmk_S x' (mem_S_of_common C.hs wt hxx' hyx'))
  have hU1 : wt.U.length = 1 := Classical.byContradiction (fun h => hno_t1 (.inl (by have := List.length_pos_of_mem wt.huU; omega)))
  have hV1 : wt.V.length = 1 := Classical.byContradiction (fun h => hno_t1 (.inr (by have := List.length_pos_of_mem wt.hvV; omega)))
  obtain ⟨_, _, hpair, hmk_eq, _⟩ := witness_pair C.hs C.hcf C.hp1 C.ht C.hmin C.hδ hxy wt hU1 hV1
  -- Show W meets A
  have hW_A : ∃ a ∈ C.at_.A, a ∈ pairW C.G x y := by
    rcases C.at_.hcov y with hyA | hyB | hyT
    · have ha3 : 3 ≤ C.at_.A.length := by have := a_ge_p2 C; have := C.hp1; omega
      have hrest_ne : (C.at_.A.erase x).erase y ≠ [] := by
        have h1 : y ∈ C.at_.A.erase x := (List.mem_erase_of_ne (fun (e : y = x) => C.hs.1 x (e ▸ hxy))).mpr hyA
        have h2 := List.length_erase_of_mem h1
        have h3 := List.length_erase_of_mem hxA
        intro h; rw [h] at h2; simp at h2; omega
      obtain ⟨z0, hz0⟩ := List.exists_mem_of_ne_nil _ hrest_ne
      have hz0_ny : z0 ≠ y := fun e => by subst e; exact List.Nodup.not_mem_erase (C.at_.hAn.erase x) hz0
      have hz0' := List.mem_of_mem_erase hz0
      have hz0_nx : z0 ≠ x := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hAn hz0'
      have hz0A := List.mem_of_mem_erase hz0'
      obtain ⟨_, _, _, hcon, _, _, _, _⟩ := allComps_spec C.hs (complL_nodup C.at_.T) (adjB_iff C.G)
      have hrr : Reach C.G C.at_.T z0 x := Reach.of_reachIn (fun u hu => (mem_complL_iff C.at_.T u).mp hu) (hcon C.at_.A C.at_.hAmem z0 hz0A x hxA)
      obtain ⟨m, hm⟩ := reach_to_walk C.at_.hbdyA hrr hz0A
      have hfind : ∀ {k : Nat} {a b : Fin n}, IsWalk C.G C.at_.A k a b → a ≠ x → a ≠ y → (b = x ∨ b = y) →
          ∃ w ∈ C.at_.A, w ∈ pairW C.G x y := by
        intro k; induction k with
        | zero => intro a b hw h1 h2 hb; rcases hb with rfl | rfl; exact False.elim (h1 hw.2); exact False.elim (h2 hw.2)
        | succ k ih =>
          intro a b ⟨haA, z, haz, hzb⟩ h1 h2 hb
          by_cases hz_xy : z = x ∨ z = y
          · rcases hz_xy with hz1 | hz2
            · rw [hz1] at haz; exact ⟨a, haA, (mem_pairW_iff C.G x y a).mpr ⟨.inl (C.hs.2 _ _ haz), h1, h2⟩⟩
            · rw [hz2] at haz; exact ⟨a, haA, (mem_pairW_iff C.G x y a).mpr ⟨.inr (C.hs.2 _ _ haz), h1, h2⟩⟩
          · exact ih hzb (fun e => hz_xy (.inl e)) (fun e => hz_xy (.inr e)) hb
      exact hfind hm hz0_nx hz0_ny (.inl rfl)
    · exact False.elim (C.at_.hAB_noE x hxA y hyB hxy)
    · have hge2 := C.T_nbrs_ge2 hyT
      obtain ⟨x', hx'm, hne'⟩ : ∃ x' ∈ nbrsIn C.G y C.at_.A, x' ≠ x := by
        cases h : nbrsIn C.G y C.at_.A with
        | nil => rw [h] at hge2; simp at hge2
        | cons a r =>
          cases r with
          | nil => rw [h] at hge2; simp at hge2
          | cons b _ =>
            by_cases hax : a = x
            · have hnd := nbrsIn_nodup C.G y C.at_.A; rw [h] at hnd
              exact ⟨b, by simp, fun hbx => (List.nodup_cons.mp hnd).1 (by simp [hbx.trans hax.symm])⟩
            · exact ⟨a, by simp, hax⟩
      obtain ⟨hx'A, hyx'⟩ := (mem_nbrsIn_iff C.G y C.at_.A x').mp hx'm
      exact ⟨x', hx'A, (mem_pairW_iff C.G x y x').mpr ⟨.inr hyx', hne', fun e => C.at_.hAT_disj x' hx'A (e ▸ hyT)⟩⟩
  have hW_le : (pairW C.G x y).length ≤ C.k + 2 * C.p0 - 1 := by
    apply Classical.byContradiction; intro hgt
    change (pairW C.G x y).length + _ + _ ≤ C.k + 2 * C.p0 at hpair
    have hWeq : (pairW C.G x y).length = C.k + 2 * C.p0 := by omega
    have hQ0 : ((pairW C.G x y).filter (fun z => wt.Ds.all (fun D => !D.any (fun w => adjB C.G z w)))).length = 0 := by
      change (pairW C.G x y).length + ((pairW C.G x y).filter (fun z => wt.Ds.all (fun D => !D.any (fun w => adjB C.G z w)))).length + _ ≤ C.k + 2 * C.p0 at hpair; omega
    obtain ⟨a, haA, haW⟩ := hW_A
    have ha_nQ : a ∉ (pairW C.G x y).filter (fun z => wt.Ds.all (fun D => !D.any (fun w => adjB C.G z w))) := by
      intro hm; have := List.length_pos_of_mem hm; omega
    exact A_unmarked C a haA (hmk_eq (by omega) a haW ha_nQ)
  exact ⟨wt, hU1, hV1, hW_le⟩

private theorem edge4_union (C : Ctx n) {x y : Fin n} (hxA : x ∈ C.at_.A) (hxy : C.G x y) :
    (unionL (cNbrs C.G x) (cNbrs C.G y)).length ≤ C.n0 + C.p0 := by
  obtain ⟨_, _, _, hW_le⟩ := pair_of_inc C hxA hxy
  have heq := C.edge_cNbrs_eq hxy
  dsimp [Ctx.n0]; have := C.hk4; omega

private theorem edge4_diff (C : Ctx n) {x y : Fin n} (hxA : x ∈ C.at_.A) (hxy : C.G x y) :
    (diffL (cNbrs C.G x) (cNbrs C.G y)).length ≤ C.p0 :=
  C.diff_le_of_union (edge4_union C hxA hxy)

/-- An internal edge `u v` in `A` maximizing `|N[u] ∪ N[v]| = n0 + c`. -/
private structure MaxEdge (C : Ctx n) where
  u : Fin n
  v : Fin n
  c : Nat
  huA : u ∈ C.at_.A
  hvA : v ∈ C.at_.A
  huv : C.G u v
  hP_eq : (unionL (cNbrs C.G u) (cNbrs C.G v)).length = C.n0 + c
  hc_ge1 : 1 ≤ c
  hc_le_p : c ≤ C.p0
  hunion_le : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, C.G x y → (unionL (cNbrs C.G x) (cNbrs C.G y)).length ≤ C.n0 + c
  hdiff_le : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, C.G x y → (diffL (cNbrs C.G x) (cNbrs C.G y)).length ≤ c
  hL_inter : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, x ≠ y → ¬ C.G x y →
    C.n0 - 2 * c ≤ (interL (cNbrs C.G x) (cNbrs C.G y)).length ∧
    (∀ w ∈ interL (cNbrs C.G x) (cNbrs C.G y), w ∈ C.at_.A ∧ w ≠ x ∧ w ≠ y)

private theorem exists_max_edge (C : Ctx n) : Nonempty (MaxEdge C) := by
  have ha := a_ge_p2 C
  let edges : List (Fin n × Fin n) :=
    (C.at_.A.flatMap (fun x => C.at_.A.map (fun y => (x, y)))).filter (fun e => adjB C.G e.1 e.2)
  have hmem_e : ∀ e, e ∈ edges ↔ e.1 ∈ C.at_.A ∧ e.2 ∈ C.at_.A ∧ C.G e.1 e.2 := fun ⟨x, y⟩ => by
    simp [edges, List.mem_filter, List.mem_flatMap, List.mem_map, adjB_iff, and_assoc]
  have hedges_ne : edges ≠ [] := by
    obtain ⟨x, hxA⟩ := List.exists_mem_of_ne_nil C.at_.A C.at_.hAne
    have hy_ex : ∃ y ∈ C.at_.A, y ≠ x := by
      cases h : C.at_.A with
      | nil => rw [h] at ha; simp at ha
      | cons a r =>
        cases r with
        | nil => rw [h] at ha; simp at ha
        | cons b _ =>
          by_cases hax : a = x
          · have hnd := C.at_.hAn; rw [h] at hnd
            exact ⟨b, by simp, fun hbx => (List.nodup_cons.mp hnd).1 (by simp [hbx.trans hax.symm])⟩
          · exact ⟨a, by simp, hax⟩
    obtain ⟨y, hyA, hne⟩ := hy_ex
    obtain ⟨_, _, _, hcon, _, _, _, _⟩ := allComps_spec C.hs (complL_nodup C.at_.T) (adjB_iff C.G)
    have hrr := Reach.of_reachIn (fun u hu => (mem_complL_iff C.at_.T u).mp hu) (hcon C.at_.A C.at_.hAmem x hxA y hyA)
    obtain ⟨m, hm⟩ := reach_to_walk C.at_.hbdyA hrr hxA
    cases m with
    | zero => exact False.elim (hne hm.2.symm)
    | succ m' =>
      obtain ⟨_, w, hxw, hwr⟩ := hm
      exact List.ne_nil_of_mem ((hmem_e (x, w)).mpr ⟨hxA, walk_start_A hwr, hxw⟩)
  let sz : Fin n × Fin n → Nat := fun e => (unionL (cNbrs C.G e.1) (cNbrs C.G e.2)).length
  obtain ⟨e, hem, hmax⟩ := exists_min_of_nonempty hedges_ne (fun e => (2 * n + 1) - sz e)
  have ⟨huA, hvA, huv⟩ := (hmem_e e).mp hem
  have hP_ge : C.n0 ≤ sz e := by
    have hle := nodup_len_le_of_subset (ys := unionL (cNbrs C.G e.1) (cNbrs C.G e.2)) (cNbrs_nodup C.G e.1)
      (fun w hw => (mem_unionL_iff (cNbrs C.G e.1) (cNbrs C.G e.2) w).mpr (.inl hw))
    have := C.cNbrs_ge e.1; dsimp [sz]; omega
  have hP_le : sz e ≤ C.n0 + C.p0 := edge4_union C huA huv
  let c := sz e - C.n0
  have hP_eq : sz e = C.n0 + c := by omega
  have hc_le_p : c ≤ C.p0 := by omega
  have hsz_le : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, C.G x y → (unionL (cNbrs C.G x) (cNbrs C.G y)).length ≤ C.n0 + c := by
    intro x hxA y hyA hxy
    have h1 := hmax (x, y) ((hmem_e (x, y)).mpr ⟨hxA, hyA, hxy⟩)
    have h2 : sz (x, y) ≤ 2 * n := by
      have hle := nodup_len_le_of_subset (unionL_nodup (cNbrs C.G x) (cNbrs C.G y)) (fun w _ => List.mem_finRange w)
      rw [List.length_finRange] at hle; dsimp [sz]; omega
    have h3 : sz e ≤ 2 * n := by
      have hle := nodup_len_le_of_subset (unionL_nodup (cNbrs C.G e.1) (cNbrs C.G e.2)) (fun w _ => List.mem_finRange w)
      rw [List.length_finRange] at hle; dsimp [sz]; omega
    dsimp [sz] at *; omega
  have hdiff_le : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, C.G x y → (diffL (cNbrs C.G x) (cNbrs C.G y)).length ≤ c :=
    fun x hx y hy hxy => C.diff_le_of_union (hsz_le x hx y hy hxy)
  have hcommon_in_A : ∀ {x y w : Fin n}, x ∈ C.at_.A → y ∈ C.at_.A → x ≠ y → ¬ C.G x y →
      w ∈ interL (cNbrs C.G x) (cNbrs C.G y) → w ∈ C.at_.A ∧ w ≠ x ∧ w ≠ y := by
    intro x y w hxA hyA hne hna hw
    obtain ⟨h1, h2⟩ := (mem_interL_iff _ _ w).mp hw
    have hwx : w ≠ x := fun heq => by
      rcases (mem_cNbrs_iff C.G y w).mp h2 with he | h
      · exact hne (heq.symm.trans he)
      · exact hna (C.hs.2 _ _ (heq ▸ h))
    have hwy : w ≠ y := fun heq => by
      rcases (mem_cNbrs_iff C.G x w).mp h1 with he | h
      · exact hne (he.symm.trans heq)
      · exact hna (heq ▸ h)
    have hxw : C.G x w := ((mem_cNbrs_iff C.G x w).mp h1).resolve_left hwx
    have hyw : C.G y w := ((mem_cNbrs_iff C.G y w).mp h2).resolve_left hwy
    rcases C.at_.hcov w with hwA | hwB | hwT
    · exact ⟨hwA, hwx, hwy⟩
    · exact False.elim (C.at_.hAB_noE x hxA w hwB hxw)
    · exact False.elim (hna (C.T_clique hwT x ((mem_nbrsIn_iff C.G w C.at_.A x).mpr ⟨hxA, C.hs.2 _ _ hxw⟩)
        y ((mem_nbrsIn_iff C.G w C.at_.A y).mpr ⟨hyA, C.hs.2 _ _ hyw⟩) hne))
  have hdist2 : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, x ≠ y → ¬ C.G x y →
      ∃ m ∈ C.at_.A, C.G x m ∧ C.G m y := by
    intro x hxA y hyA hne hna
    obtain ⟨_, _, _, hcon, _, _, _, _⟩ := allComps_spec C.hs (complL_nodup C.at_.T) (adjB_iff C.G)
    have hrr := Reach.of_reachIn (fun u hu => (mem_complL_iff C.at_.T u).mp hu) (hcon C.at_.A C.at_.hAmem x hxA y hyA)
    obtain ⟨len, hw, hmin_l⟩ := exists_min_nat (P := fun l => IsWalk C.G C.at_.A l x y) (reach_to_walk C.at_.hbdyA hrr hxA)
    match len, hw with
    | 0, hw0 => exact False.elim (hne hw0.2)
    | 1, ⟨_, z, hxz, _, hzy⟩ => exact False.elim (hna (hzy ▸ hxz))
    | 2, ⟨_, m, hxm, ⟨hmA, z, hmz, _, hzy⟩⟩ => exact ⟨m, hmA, hxm, hzy ▸ hmz⟩
    | m + 3, ⟨hx0A, x1, h01, ⟨hx1A, x2, h12, ⟨hx2A, x3, h23, htail⟩⟩⟩ =>
      exfalso
      have hx3A : x3 ∈ C.at_.A := walk_start_A htail
      by_cases heq03 : x = x3
      · have := hmin_l m (by rwa [← heq03] at htail); omega
      · by_cases he03 : C.G x x3
        · have := hmin_l (m + 1) ⟨hx0A, x3, he03, htail⟩; omega
        · have hd03 : (diffL (cNbrs C.G x) (cNbrs C.G x3)).length ≤ 3 * c := by
            have h1 := Ctx.diff_tri (X := cNbrs C.G x) (Y := cNbrs C.G x1) (Z := cNbrs C.G x3) (cNbrs_nodup C.G x)
            have h2 := Ctx.diff_tri (X := cNbrs C.G x1) (Y := cNbrs C.G x2) (Z := cNbrs C.G x3) (cNbrs_nodup C.G x1)
            have := hdiff_le x hx0A x1 hx1A h01
            have := hdiff_le x1 hx1A x2 hx2A h12
            have := hdiff_le x2 hx2A x3 hx3A h23
            omega
          have hinter_pos : 0 < (interL (cNbrs C.G x) (cNbrs C.G x3)).length := by
            have h1 := Ctx.diff_add_inter (X := cNbrs C.G x) (Y := cNbrs C.G x3) (cNbrs_nodup C.G x)
            have h2 := C.cNbrs_ge x
            have := C.hk_par; dsimp [Ctx.n0] at h2; omega
          obtain ⟨w, hwm⟩ := List.exists_mem_of_ne_nil (interL (cNbrs C.G x) (cNbrs C.G x3)) (fun h => by rw [h] at hinter_pos; simp at hinter_pos)
          obtain ⟨hwA, hw0, hw3⟩ := hcommon_in_A hx0A hx3A heq03 he03 hwm
          obtain ⟨h1, h2⟩ := (mem_interL_iff (cNbrs C.G x) (cNbrs C.G x3) w).mp hwm
          have h0w : C.G x w := ((mem_cNbrs_iff C.G x w).mp h1).resolve_left hw0
          have hw3r : C.G w x3 := C.hs.2 _ _ (((mem_cNbrs_iff C.G x3 w).mp h2).resolve_left hw3)
          have := hmin_l (m + 2) ⟨hx0A, w, h0w, ⟨hwA, x3, hw3r, htail⟩⟩
          omega
  have hL_inter : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, x ≠ y → ¬ C.G x y →
      C.n0 - 2 * c ≤ (interL (cNbrs C.G x) (cNbrs C.G y)).length ∧
      (∀ w ∈ interL (cNbrs C.G x) (cNbrs C.G y), w ∈ C.at_.A ∧ w ≠ x ∧ w ≠ y) := by
    intro x hxA y hyA hne hna
    obtain ⟨m, hmA, hxm, hmy⟩ := hdist2 x hxA y hyA hne hna
    have hd : (diffL (cNbrs C.G x) (cNbrs C.G y)).length ≤ 2 * c := by
      have h1 := Ctx.diff_tri (X := cNbrs C.G x) (Y := cNbrs C.G m) (Z := cNbrs C.G y) (cNbrs_nodup C.G x)
      have := hdiff_le x hxA m hmA hxm
      have := hdiff_le m hmA y hyA hmy
      omega
    have h1 := Ctx.diff_add_inter (X := cNbrs C.G x) (Y := cNbrs C.G y) (cNbrs_nodup C.G x)
    have h2 := C.cNbrs_ge x
    exact ⟨by omega, fun w hw => hcommon_in_A hxA hyA hne hna hw⟩
  have hc_ge1 : 1 ≤ c := Classical.byContradiction (fun h0 => by
    have hc0 : c = 0 := by omega
    have hdiff0 : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, C.G x y → ∀ w, w ∈ cNbrs C.G x ↔ w ∈ cNbrs C.G y := by
      intro x hxA y hyA hxy w
      have h1 := hdiff_le x hxA y hyA hxy
      have h2 := hdiff_le y hyA x hxA (C.hs.2 _ _ hxy)
      have hd0 : ∀ a b : Fin n, (diffL (cNbrs C.G a) (cNbrs C.G b)).length = 0 → ∀ z ∈ cNbrs C.G a, z ∈ cNbrs C.G b := by
        intro a b hz z hza; apply Classical.byContradiction; intro hzb
        have := List.length_pos_of_mem ((mem_diffL_iff _ _ z).mpr ⟨hza, hzb⟩); omega
      exact ⟨hd0 x y (by omega) w, hd0 y x (by omega) w⟩
    have hwalk_same : ∀ {m : Nat} {a b : Fin n}, IsWalk C.G C.at_.A m a b → ∀ w, w ∈ cNbrs C.G a ↔ w ∈ cNbrs C.G b := by
      intro m; induction m with
      | zero => intro a b hw w; rw [hw.2]
      | succ m ih =>
        intro a b ⟨haA, z, haz, hzw⟩ w
        exact (hdiff0 a haA z (walk_start_A hzw) haz w).trans (ih hzw w)
    have hsame : ∀ x ∈ C.at_.A, ∀ w, w ∈ cNbrs C.G x ↔ w ∈ cNbrs C.G e.1 := fun x hxA => by
      obtain ⟨_, _, _, hcon, _, _, _, _⟩ := allComps_spec C.hs (complL_nodup C.at_.T) (adjB_iff C.G)
      have hrr := Reach.of_reachIn (fun u hu => (mem_complL_iff C.at_.T u).mp hu) (hcon C.at_.A C.at_.hAmem x hxA e.1 huA)
      obtain ⟨m, hm⟩ := reach_to_walk C.at_.hbdyA hrr hxA
      exact hwalk_same hm
    have hAT_eq : ∀ w, w ∈ unionL (cNbrs C.G e.1) (cNbrs C.G e.2) ↔ w ∈ C.at_.A ++ C.at_.T := fun w => by
      rw [mem_unionL_iff, List.mem_append]; constructor
      · rintro (h | h)
        · rcases (mem_cNbrs_iff C.G e.1 w).mp h with he | hw
          · exact .inl (he ▸ huA)
          · rcases C.at_.hcov w with hA | hB | hT; exact .inl hA; exact False.elim (C.at_.hAB_noE e.1 huA w hB hw); exact .inr hT
        · rcases (mem_cNbrs_iff C.G e.2 w).mp h with he | hw
          · exact .inl (he ▸ hvA)
          · rcases C.at_.hcov w with hA | hB | hT; exact .inl hA; exact False.elim (C.at_.hAB_noE e.2 hvA w hB hw); exact .inr hT
      · rintro (hwA | hwT)
        · exact .inl ((hsame w hwA w).mp ((mem_cNbrs_iff C.G w w).mpr (.inl rfl)))
        · obtain ⟨_, x, hxA, hxw⟩ := (mem_bdy_iff C.G C.at_.A w).mp ((C.at_.hbdyA w).mpr hwT)
          exact .inl ((hsame x hxA w).mp ((mem_cNbrs_iff C.G x w).mpr (.inr hxw)))
    have hAT_n : (C.at_.A ++ C.at_.T).Nodup := List.nodup_append.mpr
      ⟨C.at_.hAn, C.at_.hTcut.1, fun a ha' t ht heq => C.at_.hAT_disj a ha' (heq ▸ ht)⟩
    have heq := nodup_len_eq_of_iff (unionL_nodup (cNbrs C.G e.1) (cNbrs C.G e.2)) hAT_n hAT_eq
    rw [List.length_append, C.at_.hTlen] at heq
    have := C.cNbrs_ge e.1; dsimp [sz, Ctx.n0] at hP_eq; omega)
  exact ⟨{ u := e.1, v := e.2, c := c, huA := huA, hvA := hvA, huv := huv,
           hP_eq := hP_eq, hc_ge1 := hc_ge1, hc_le_p := hc_le_p,
           hunion_le := hsz_le, hdiff_le := hdiff_le, hL_inter := hL_inter }⟩

/-- Section 5: exclude `c = 1`. -/
private theorem case_c_eq_1 (C : Ctx n) (me : MaxEdge C) (hc1 : me.c = 1) : False := by
  -- Step 1: every x ∈ A seeing T has clique N_A(x), hence is universal in A, so A is a clique
  have hNA_cliq : ∀ x ∈ C.at_.A, (∃ s ∈ C.at_.T, C.G x s) →
      ∀ y ∈ C.at_.A, ∀ z ∈ C.at_.A, C.G x y → C.G x z → y ≠ z → C.G y z := by
    intro x hxA ⟨s, hsT, hxs⟩ y hyA z hzA hxy hxz hyz
    apply Classical.byContradiction; intro hna
    have hz_in : z ∈ diffL (cNbrs C.G x) (cNbrs C.G y) :=
      (mem_diffL_iff _ _ z).mpr ⟨(mem_cNbrs_iff C.G x z).mpr (.inr hxz), fun h =>
        hna (((mem_cNbrs_iff C.G y z).mp h).resolve_left (fun e => hyz e.symm))⟩
    have hd_le1 : (diffL (cNbrs C.G x) (cNbrs C.G y)).length ≤ 1 := by
      have := me.hdiff_le x hxA y hyA hxy; omega
    have huniq : ∀ w ∈ cNbrs C.G x, w ≠ z → w ∈ cNbrs C.G y := fun w hwx hwz =>
      Classical.byContradiction (fun hwy => by
        have hle := nodup_len_le_of_subset (ys := diffL (cNbrs C.G x) (cNbrs C.G y))
          (by simp [hwz.symm] : ([z, w] : List (Fin n)).Nodup)
          (fun q hq => by rcases List.mem_cons.mp hq with h1 | h2; rw [h1]; exact hz_in; rw [List.mem_singleton.mp h2]; exact (mem_diffL_iff _ _ w).mpr ⟨hwx, hwy⟩)
        simp at hle; omega)
    have hsy : C.G s y := C.hs.2 _ _ (((mem_cNbrs_iff C.G y s).mp
      (huniq s ((mem_cNbrs_iff C.G x s).mpr (.inr hxs)) (fun e => C.at_.hAT_disj z hzA (e ▸ hsT)))).resolve_left
      (fun e => C.at_.hAT_disj y hyA (e ▸ hsT)))
    have hy_in : y ∈ diffL (cNbrs C.G x) (cNbrs C.G z) :=
      (mem_diffL_iff _ _ y).mpr ⟨(mem_cNbrs_iff C.G x y).mpr (.inr hxy), fun h =>
        hna (C.hs.2 _ _ (((mem_cNbrs_iff C.G z y).mp h).resolve_left (fun e => hyz e)))⟩
    have hd_le1' : (diffL (cNbrs C.G x) (cNbrs C.G z)).length ≤ 1 := by
      have := me.hdiff_le x hxA z hzA hxz; omega
    have hsz : C.G s z := C.hs.2 _ _ (((mem_cNbrs_iff C.G z s).mp
      (Classical.byContradiction (fun hzs => by
        have hsy_ne : y ≠ s := fun e => C.at_.hAT_disj y hyA (e ▸ hsT)
        have hle := nodup_len_le_of_subset (ys := diffL (cNbrs C.G x) (cNbrs C.G z))
          (by simp [hsy_ne] : ([y, s] : List (Fin n)).Nodup)
          (fun q hq => by rcases List.mem_cons.mp hq with h1 | h2; rw [h1]; exact hy_in; rw [List.mem_singleton.mp h2]; exact (mem_diffL_iff _ _ s).mpr ⟨(mem_cNbrs_iff C.G x s).mpr (.inr hxs), hzs⟩)
        simp at hle; omega))).resolve_left (fun e => C.at_.hAT_disj z hzA (e.symm ▸ hsT)))
    exact hna (C.T_clique hsT y ((mem_nbrsIn_iff C.G s C.at_.A y).mpr ⟨hyA, hsy⟩) z ((mem_nbrsIn_iff C.G s C.at_.A z).mpr ⟨hzA, hsz⟩) hyz)
  have hA_cliq : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, x ≠ y → C.G x y := by
    have hs_ex : ∃ s, s ∈ C.at_.T := List.exists_mem_of_ne_nil C.at_.T (fun h => by have := C.at_.hTlen; rw [h] at this; simp at this; have := C.hk4; omega)
    obtain ⟨s0, hs0T⟩ := hs_ex
    obtain ⟨_, x0, hx0A, hx0s0⟩ := (mem_bdy_iff C.G C.at_.A s0).mp ((C.at_.hbdyA s0).mpr hs0T)
    have huniv : ∀ y ∈ C.at_.A, y ≠ x0 → C.G x0 y := fun y hyA hne =>
      Classical.byContradiction (fun hna => by
        have hge2 := C.T_nbrs_ge2 hs0T
        obtain ⟨x', hx'm, hne'⟩ : ∃ x' ∈ nbrsIn C.G s0 C.at_.A, x' ≠ x0 := by
          cases h : nbrsIn C.G s0 C.at_.A with
          | nil => rw [h] at hge2; simp at hge2
          | cons a r =>
            cases r with
            | nil => rw [h] at hge2; simp at hge2
            | cons b _ =>
              by_cases hax : a = x0
              · have hnd := nbrsIn_nodup C.G s0 C.at_.A; rw [h] at hnd
                exact ⟨b, by simp, fun hbx => (List.nodup_cons.mp hnd).1 (by simp [hbx.trans hax.symm])⟩
              · exact ⟨a, by simp, hax⟩
        obtain ⟨hx'A, hs0x'⟩ := (mem_nbrsIn_iff C.G s0 C.at_.A x').mp hx'm
        have hx0x' := C.T_clique hs0T x0 ((mem_nbrsIn_iff C.G s0 C.at_.A x0).mpr ⟨hx0A, C.hs.2 _ _ hx0s0⟩) x' hx'm hne'.symm
        have hx'y : ¬ C.G x' y := fun h =>
          hna (hNA_cliq x' hx'A ⟨s0, hs0T, C.hs.2 _ _ hs0x'⟩ x0 hx0A y hyA (C.hs.2 _ _ hx0x') h hne.symm)
        have hs0y : ¬ C.G s0 y := fun h =>
          hna (C.T_clique hs0T x0 ((mem_nbrsIn_iff C.G s0 C.at_.A x0).mpr ⟨hx0A, C.hs.2 _ _ hx0s0⟩) y ((mem_nbrsIn_iff C.G s0 C.at_.A y).mpr ⟨hyA, h⟩) hne.symm)
        have hnd3 : ([x0, x', s0] : List (Fin n)).Nodup := by
          have h1 : x0 ≠ s0 := fun e => C.at_.hAT_disj x0 hx0A (e ▸ hs0T)
          have h2 : x' ≠ s0 := fun e => C.at_.hAT_disj x' hx'A (e ▸ hs0T)
          simp [hne'.symm, h1, h2]
        have hsub : ∀ w ∈ [x0, x', s0], w ∈ diffL (cNbrs C.G x0) (cNbrs C.G y) := fun w hw => by
          rcases List.mem_cons.mp hw with h1 | hw'
          · rw [h1]; exact (mem_diffL_iff _ _ x0).mpr ⟨(mem_cNbrs_iff C.G x0 x0).mpr (.inl rfl), fun h => hna (C.hs.2 _ _ (((mem_cNbrs_iff C.G y x0).mp h).resolve_left hne.symm))⟩
          · rcases List.mem_cons.mp hw' with h2 | hw''
            · rw [h2]; exact (mem_diffL_iff _ _ x').mpr ⟨(mem_cNbrs_iff C.G x0 x').mpr (.inr hx0x'), fun h =>
                hx'y (C.hs.2 _ _ (((mem_cNbrs_iff C.G y x').mp h).resolve_left (fun e => hna (e ▸ hx0x'))))⟩
            · rw [List.mem_singleton.mp hw'']
              exact (mem_diffL_iff _ _ s0).mpr ⟨(mem_cNbrs_iff C.G x0 s0).mpr (.inr hx0s0), fun h => hs0y (C.hs.2 _ _ (((mem_cNbrs_iff C.G y s0).mp h).resolve_left (fun e => C.at_.hAT_disj y hyA (e.symm ▸ hs0T))))⟩
        have hle := nodup_len_le_of_subset hnd3 hsub
        have ⟨hinter, hmemA⟩ := me.hL_inter x0 hx0A y hyA hne.symm hna
        have hge0 := C.cNbrs_ge x0
        obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil (interL (cNbrs C.G x0) (cNbrs C.G y))
          (fun h => by rw [h] at hinter; simp at hinter; have := C.hk4; dsimp [Ctx.n0] at hinter; omega)
        obtain ⟨hmA, hm0, hmy⟩ := hmemA m hm
        obtain ⟨h1, h2⟩ := (mem_interL_iff (cNbrs C.G x0) (cNbrs C.G y) m).mp hm
        have hx0m : C.G x0 m := ((mem_cNbrs_iff C.G x0 m).mp h1).resolve_left hm0
        have hmy' : C.G m y := C.hs.2 _ _ (((mem_cNbrs_iff C.G y m).mp h2).resolve_left hmy)
        have htri := Ctx.diff_tri (X := cNbrs C.G x0) (Y := cNbrs C.G m) (Z := cNbrs C.G y) (cNbrs_nodup C.G x0)
        have hd1 := me.hdiff_le x0 hx0A m hmA hx0m
        have hd2 := me.hdiff_le m hmA y hyA hmy'
        change 3 ≤ (diffL (cNbrs C.G x0) (cNbrs C.G y)).length at hle
        have := C.hk4; dsimp [Ctx.n0] at *; omega)
    intro y hyA z hzA hyz
    by_cases hy0 : y = x0
    · exact hy0 ▸ huniv z hzA (fun e => hyz (hy0.trans e.symm))
    · by_cases hz0 : z = x0
      · exact hz0 ▸ C.hs.2 _ _ (huniv y hyA hy0)
      · exact hNA_cliq x0 hx0A ⟨s0, hs0T, hx0s0⟩ y hyA z hzA (huniv y hyA hy0) (huniv z hzA hz0) hyz
  -- Define T_x = nbrsIn C.G x C.at_.T and j = n0 - a
  let Tx (x : Fin n) := nbrsIn C.G x C.at_.T
  let j := C.n0 - C.at_.A.length
  have ha_ge : C.p0 + 2 ≤ C.at_.A.length := a_ge_p2 C
  have hTx_ge : ∀ x ∈ C.at_.A, j ≤ (Tx x).length := fun x hxA => by
    have hsub : ∀ w ∈ cNbrs C.G x, w ∈ C.at_.A ++ Tx x := fun w hw => by
      rcases (mem_cNbrs_iff C.G x w).mp hw with rfl | hxw
      · exact List.mem_append.mpr (.inl hxA)
      · rcases C.at_.hcov w with hA | hB | hT
        · exact List.mem_append.mpr (.inl hA)
        · exact False.elim (C.at_.hAB_noE x hxA w hB hxw)
        · exact List.mem_append.mpr (.inr ((mem_nbrsIn_iff C.G x C.at_.T w).mpr ⟨hT, hxw⟩))
    have hle := nodup_len_le_of_subset (cNbrs_nodup C.G x) hsub
    rw [List.length_append] at hle; have := C.cNbrs_ge x; dsimp [j]; omega
  have hTx_union_le : ∀ x ∈ C.at_.A, ∀ y ∈ C.at_.A, x ≠ y → (unionL (Tx x) (Tx y)).length ≤ j + 1 := by
    intro x hxA y hyA hxy
    have hnd := List.nodup_append.mpr ⟨C.at_.hAn, unionL_nodup (Tx x) (Tx y), fun a ha b hb e => by
      subst e; rcases (mem_unionL_iff _ _ a).mp hb with h | h
      · exact C.at_.hAT_disj a ha ((mem_nbrsIn_iff C.G x C.at_.T a).mp h).1
      · exact C.at_.hAT_disj a ha ((mem_nbrsIn_iff C.G y C.at_.T a).mp h).1⟩
    have hsub : ∀ w ∈ C.at_.A ++ unionL (Tx x) (Tx y), w ∈ unionL (cNbrs C.G x) (cNbrs C.G y) := fun w hw => by
      apply (mem_unionL_iff _ _ w).mpr
      rcases List.mem_append.mp hw with hA | hT
      · by_cases hwx : w = x; · exact .inl ((mem_cNbrs_iff C.G x w).mpr (.inl hwx))
        · exact .inl ((mem_cNbrs_iff C.G x w).mpr (.inr (hA_cliq x hxA w hA (Ne.symm hwx))))
      · rcases (mem_unionL_iff _ _ w).mp hT with h | h
        · exact .inl ((mem_cNbrs_iff C.G x w).mpr (.inr ((mem_nbrsIn_iff C.G x C.at_.T w).mp h).2))
        · exact .inr ((mem_cNbrs_iff C.G y w).mpr (.inr ((mem_nbrsIn_iff C.G y C.at_.T w).mp h).2))
    have hle := nodup_len_le_of_subset hnd hsub
    have hsum_le := me.hunion_le x hxA y hyA (hA_cliq x hxA y hyA hxy)
    rw [List.length_append] at hle; dsimp [j]; omega
  -- Cleaner: establish a <= n0 - 1 via T nonempty and any Tx having size <= k
  by_cases ha_eq : C.at_.A.length = C.p0 + 2
  · -- Subcase a = p0 + 2 (j = k - 1)
    have hj_eq : j = C.k - 1 := by dsimp [j, Ctx.n0]; omega
    have hno_cov_AT : ∀ x ∈ C.at_.A, ∀ s ∈ C.at_.T, C.G x s → ¬ (∀ t ∈ C.at_.T, t ∈ Tx x ∨ t = s ∨ C.G s t) := by
      intro x hxA s hsT hxs hcovT
      obtain ⟨wt, hU1, hV1, _⟩ := pair_of_inc C hxA hxs
      let W := pairW C.G x s
      let Q := W.filter (fun z => wt.Ds.all (fun D => !D.any (fun w => adjB C.G z w)))
      have hW_ge : C.k + C.p0 + 1 ≤ W.length := by
        obtain ⟨_, b, hbB, hbs⟩ := (mem_bdy_iff C.G C.at_.B s).mp ((C.at_.hbdyB s).mpr hsT)
        let L := C.at_.A.erase x ++ (C.at_.T.erase s ++ [b])
        have hnd : L.Nodup := List.nodup_append.mpr ⟨C.at_.hAn.erase x,
          List.nodup_append.mpr ⟨C.at_.hTcut.1.erase s, by simp, fun z hz w hw e => by
            subst e; rw [List.mem_singleton.mp hw] at hz; exact C.at_.hBT_disj b hbB (List.mem_of_mem_erase hz)⟩,
          fun z hz w hw e => by
            subst e; rcases List.mem_append.mp hw with h1 | h2
            · exact C.at_.hAT_disj z (List.mem_of_mem_erase hz) (List.mem_of_mem_erase h1)
            · rw [List.mem_singleton.mp h2] at hz; exact C.at_.hAB_disj b (List.mem_of_mem_erase hz) hbB⟩
        have hsub : ∀ w ∈ L, w ∈ W := fun w hw => by
          rcases List.mem_append.mp hw with h1 | h2
          · have hwA := List.mem_of_mem_erase h1
            have hne : w ≠ x := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hAn h1
            exact (mem_pairW_iff C.G x s w).mpr ⟨.inl (hA_cliq x hxA w hwA hne.symm), hne, fun e => C.at_.hAT_disj w hwA (e ▸ hsT)⟩
          · rcases List.mem_append.mp h2 with h21 | h22
            · have hwT := List.mem_of_mem_erase h21
              have hne : w ≠ s := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hTcut.1 h21
              rcases hcovT w hwT with h | h | h
              · exact (mem_pairW_iff C.G x s w).mpr ⟨.inl ((mem_nbrsIn_iff C.G x C.at_.T w).mp h).2, fun e => C.at_.hAT_disj x hxA (e ▸ hwT), hne⟩
              · exact False.elim (hne h)
              · exact (mem_pairW_iff C.G x s w).mpr ⟨.inr h, fun e => C.at_.hAT_disj x hxA (e ▸ hwT), hne⟩
            · rw [List.mem_singleton.mp h22]
              exact (mem_pairW_iff C.G x s b).mpr ⟨.inr (C.hs.2 _ _ hbs), fun e => C.at_.hAB_disj x hxA (e ▸ hbB), fun e => C.at_.hBT_disj b hbB (e ▸ hsT)⟩
        have hle := nodup_len_le_of_subset hnd hsub
        simp [L, List.length_append, List.length_erase_of_mem hxA, List.length_erase_of_mem hsT, ha_eq, C.at_.hTlen] at hle
        have := C.hk4; omega
      have hQ_ge : C.p0 + 1 ≤ Q.length := by
        have hsub : ∀ y ∈ C.at_.A.erase x, y ∈ Q := fun y hy => by
          have hyA := List.mem_of_mem_erase hy
          have hne : y ≠ x := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hAn hy
          have hyW : y ∈ W := (mem_pairW_iff C.G x s y).mpr ⟨.inl (hA_cliq x hxA y hyA hne.symm), hne, fun e => C.at_.hAT_disj y hyA (e ▸ hsT)⟩
          refine List.mem_filter.mpr ⟨hyW, List.all_eq_true.mpr (fun D hD => ?_)⟩
          cases hh : D.any (fun z => adjB C.G y z)
          · rfl
          · exfalso; rcases List.any_eq_true.mp hh with ⟨z, hzD, hyz⟩
            have hyz' := (adjB_iff C.G y z).mp hyz
            rcases C.at_.hcov z with hzA | hzB | hzT
            · by_cases e : z = x
              · exact wt.hDs_U D hD x (e ▸ hzD) wt.huU
              · exact wt.hDs_noE_U D hD z hzD x wt.huU (C.hs.2 _ _ (hA_cliq x hxA z hzA (Ne.symm e)))
            · exact C.at_.hAB_noE y hyA z hzB hyz'
            · rcases hcovT z hzT with h | h | h
              · exact wt.hDs_noE_U D hD z hzD x wt.huU (C.hs.2 _ _ ((mem_nbrsIn_iff C.G x C.at_.T z).mp h).2)
              · exact wt.hDs_V D hD s (h ▸ hzD) wt.hvV
              · exact wt.hDs_noE_V D hD z hzD s wt.hvV (C.hs.2 _ _ h)
        have hle := nodup_len_le_of_subset (C.at_.hAn.erase x) hsub
        rw [List.length_erase_of_mem hxA, ha_eq] at hle; omega
      obtain ⟨_, _, hpair, _, _⟩ := witness_pair C.hs C.hcf C.hp1 C.ht C.hmin C.hδ hxs wt hU1 hV1
      have hpair' : W.length + Q.length ≤ C.k + 2 * C.p0 :=
        Nat.le_trans (Nat.le_add_right (W.length + Q.length) ((wt.Ds.map (fun D => (bdy C.G D).length - C.k)).sum)) hpair
      omega
    obtain ⟨x, hxA⟩ := List.exists_mem_of_ne_nil C.at_.A C.at_.hAne
    have hTx_lt : (Tx x).length < C.at_.T.length := Classical.byContradiction (fun hge => by
      have hall : ∀ t, t ∈ Tx x ↔ t ∈ C.at_.T := nodup_sub_eq_iff (nbrsIn_nodup C.G x C.at_.T) C.at_.hTcut.1
        (fun t ht => ((mem_nbrsIn_iff C.G x C.at_.T t).mp ht).1) (Nat.le_antisymm (nodup_len_le_of_subset (nbrsIn_nodup C.G x C.at_.T) (fun t ht => ((mem_nbrsIn_iff C.G x C.at_.T t).mp ht).1)) (by omega))
      obtain ⟨s, hsT⟩ := List.exists_mem_of_ne_nil C.at_.T (fun h => by have := C.at_.hTlen; rw [h] at this; simp at this; have := C.hk4; omega)
      exact hno_cov_AT x hxA s hsT ((mem_nbrsIn_iff C.G x C.at_.T s).mp ((hall s).mpr hsT)).2 (fun t ht => .inl ((hall t).mpr ht)))
    obtain ⟨z, hzT, hz_nTx⟩ : ∃ z ∈ C.at_.T, z ∉ Tx x := Classical.byContradiction (fun hno => by
      have hle := nodup_len_le_of_subset C.at_.hTcut.1 (fun t ht => Classical.byContradiction (fun hn => hno ⟨t, ht, hn⟩))
      omega)
    have hTx_eq : (Tx x).length = C.k - 1 := by
      have := hTx_ge x hxA; rw [C.at_.hTlen] at hTx_lt; omega
    have huniq_z : ∀ t ∈ C.at_.T, t ≠ z → t ∈ Tx x := fun t htT htz =>
      Classical.byContradiction (fun hn => by
        have hle := nodup_len_le_of_subset (ys := C.at_.T)
          (List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with h1 | h'; exact htz h1; exact hn h',
           List.nodup_cons.mpr ⟨hz_nTx, nbrsIn_nodup C.G x C.at_.T⟩⟩)
          (fun w hw => by rcases List.mem_cons.mp hw with h1 | hw'; rw [h1]; exact htT; rcases List.mem_cons.mp hw' with h2 | hw''; rw [h2]; exact hzT; exact ((mem_nbrsIn_iff C.G x C.at_.T w).mp hw'').1)
        simp [hTx_eq, C.at_.hTlen] at hle; have := C.hk4; omega)
    have hNT_z0 : nbrsIn C.G z C.at_.T = [] := Classical.byContradiction (fun hne => by
      obtain ⟨s, hsm⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hsT, hzs⟩ := (mem_nbrsIn_iff C.G z C.at_.T s).mp hsm
      have hsz_ne : s ≠ z := fun e => C.hs.1 z (e ▸ hzs)
      have hsTx := huniq_z s hsT hsz_ne
      exact hno_cov_AT x hxA s hsT ((mem_nbrsIn_iff C.G x C.at_.T s).mp hsTx).2 (fun t htT => by
        by_cases htz : t = z; · exact .inr (.inr (htz ▸ C.hs.2 _ _ hzs))
        · exact .inl (huniq_z t htT htz)))
    obtain ⟨_, y, hyA, hyz⟩ := (mem_bdy_iff C.G C.at_.A z).mp ((C.at_.hbdyA z).mpr hzT)
    have hNB_le : (nbrsIn C.G z C.at_.B).length ≤ C.p0 := by
      have hsub : ∀ w ∈ nbrsIn C.G z C.at_.B, w ∈ diffL (cNbrs C.G z) (cNbrs C.G y) := fun w hw => by
        obtain ⟨hwB, hzw⟩ := (mem_nbrsIn_iff C.G z C.at_.B w).mp hw
        exact (mem_diffL_iff _ _ w).mpr ⟨(mem_cNbrs_iff C.G z w).mpr (.inr hzw), fun h => by
          rcases (mem_cNbrs_iff C.G y w).mp h with he | hyw
          · exact C.at_.hAB_disj y hyA (he ▸ hwB)
          · exact C.at_.hAB_noE y hyA w hwB hyw⟩
      have hle := nodup_len_le_of_subset (nbrsIn_nodup C.G z C.at_.B) hsub
      have h1 := C.diff_le_of_union (x := z) (y := y) (m := C.p0) (by
        have heq := nodup_len_eq_of_iff (unionL_nodup (cNbrs C.G z) (cNbrs C.G y))
          (unionL_nodup (cNbrs C.G y) (cNbrs C.G z)) (fun w => by simp [mem_unionL_iff, Or.comm])
        rw [heq]; exact edge4_union C hyA hyz)
      omega
    have hNA_le : (nbrsIn C.G z C.at_.A).length ≤ C.at_.A.length - 1 := by
      have hsub : ∀ w ∈ nbrsIn C.G z C.at_.A, w ∈ C.at_.A.erase x := fun w hw => by
        obtain ⟨hwA, hzw⟩ := (mem_nbrsIn_iff C.G z C.at_.A w).mp hw
        have hwx : w ≠ x := fun e => hz_nTx ((mem_nbrsIn_iff C.G x C.at_.T z).mpr ⟨hzT, C.hs.2 _ _ (e ▸ hzw)⟩)
        exact (List.mem_erase_of_ne hwx).mpr hwA
      have hle := nodup_len_le_of_subset (nbrsIn_nodup C.G z C.at_.A) hsub
      rwa [List.length_erase_of_mem hxA] at hle
    have hdeg_ub : (nbrs C.G z).length ≤ (nbrsIn C.G z C.at_.A).length + (nbrsIn C.G z C.at_.B).length := by
      have hsub : ∀ w ∈ nbrs C.G z, w ∈ nbrsIn C.G z C.at_.A ++ nbrsIn C.G z C.at_.B := fun w hw => by
        have hzw := (mem_nbrs_iff C.G z w).mp hw
        rcases C.at_.hcov w with hA | hB | hT
        · exact List.mem_append.mpr (.inl ((mem_nbrsIn_iff C.G z C.at_.A w).mpr ⟨hA, hzw⟩))
        · exact List.mem_append.mpr (.inr ((mem_nbrsIn_iff C.G z C.at_.B w).mpr ⟨hB, hzw⟩))
        · have : w ∈ nbrsIn C.G z C.at_.T := (mem_nbrsIn_iff C.G z C.at_.T w).mpr ⟨hT, hzw⟩
          rw [hNT_z0] at this; cases this
      have hle := nodup_len_le_of_subset (nbrs_nodup C.G z) hsub
      rwa [List.length_append] at hle
    have := C.nbrs_ge z; have := C.hk_par; have := C.hp_odd; omega
  · -- Subcase a > p0 + 2 (1 <= j <= k - 2)
    have ha_gt : C.p0 + 3 ≤ C.at_.A.length := by omega
    have hj_le : j ≤ C.k - 2 := by dsimp [j, Ctx.n0]; omega
    have hj_ge1 : 1 ≤ j := by
      apply Classical.byContradiction; intro h0
      have ha_ge_n0 : C.n0 ≤ C.at_.A.length := by dsimp [j] at h0; omega
      have hT_ge2 : 2 ≤ C.at_.T.length := by rw [C.at_.hTlen]; have := C.hk4; omega
      obtain ⟨s1, hs1T⟩ := List.exists_mem_of_ne_nil C.at_.T (fun h => by rw [h] at hT_ge2; simp at hT_ge2)
      obtain ⟨s2, hs2m⟩ := List.exists_mem_of_ne_nil (C.at_.T.erase s1) (fun h => by
        have := List.length_erase_of_mem hs1T; rw [h] at this; simp at this; omega)
      have hs2_ne : s2 ≠ s1 := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hTcut.1 hs2m
      have hs2T := List.mem_of_mem_erase hs2m
      obtain ⟨_, x1, hx1A, hx1s1⟩ := (mem_bdy_iff C.G C.at_.A s1).mp ((C.at_.hbdyA s1).mpr hs1T)
      have hg2 := C.T_nbrs_ge2 hs2T
      obtain ⟨x2, hx2m, hx2_ne⟩ : ∃ x2 ∈ nbrsIn C.G s2 C.at_.A, x2 ≠ x1 := by
        cases h : nbrsIn C.G s2 C.at_.A with
        | nil => rw [h] at hg2; simp at hg2
        | cons a r =>
          cases r with
          | nil => rw [h] at hg2; simp at hg2
          | cons b _ =>
            by_cases hax : a = x1
            · have hnd := nbrsIn_nodup C.G s2 C.at_.A; rw [h] at hnd
              exact ⟨b, by simp, fun hbx => (List.nodup_cons.mp hnd).1 (by simp [hbx.trans hax.symm])⟩
            · exact ⟨a, by simp, hax⟩
      obtain ⟨hx2A, hs2x2⟩ := (mem_nbrsIn_iff C.G s2 C.at_.A x2).mp hx2m
      have hnd := List.nodup_append.mpr ⟨C.at_.hAn, (by simp [hs2_ne.symm] : ([s1, s2] : List (Fin n)).Nodup),
        fun a ha b hb e => by rcases List.mem_cons.mp hb with h1 | h2; exact C.at_.hAT_disj a ha (e ▸ h1 ▸ hs1T); exact C.at_.hAT_disj a ha (e ▸ List.mem_singleton.mp h2 ▸ hs2T)⟩
      have hsub : ∀ w ∈ C.at_.A ++ [s1, s2], w ∈ unionL (cNbrs C.G x1) (cNbrs C.G x2) := fun w hw => by
        apply (mem_unionL_iff _ _ w).mpr
        rcases List.mem_append.mp hw with hA | hT
        · by_cases hw1 : w = x1; exact .inl ((mem_cNbrs_iff C.G x1 w).mpr (.inl hw1))
          exact .inl ((mem_cNbrs_iff C.G x1 w).mpr (.inr (hA_cliq x1 hx1A w hA (Ne.symm hw1))))
        · rcases List.mem_cons.mp hT with h1 | h2
          · rw [h1]; exact .inl ((mem_cNbrs_iff C.G x1 s1).mpr (.inr hx1s1))
          · rw [List.mem_singleton.mp h2]; exact .inr ((mem_cNbrs_iff C.G x2 s2).mpr (.inr (C.hs.2 _ _ hs2x2)))
      have hle := nodup_len_le_of_subset hnd hsub
      have hmax := me.hunion_le x1 hx1A x2 hx2A (hA_cliq x1 hx1A x2 hx2A hx2_ne.symm)
      rw [List.length_append] at hle; simp at hle; omega
    -- Every Tx has exact size j
    have hTx_eq : ∀ x ∈ C.at_.A, (Tx x).length = j := fun x hxA => by
      have hge := hTx_ge x hxA
      apply Classical.byContradiction; intro hne
      have hge1 : j + 1 ≤ (Tx x).length := by omega
      have hT_sub : ∀ t ∈ C.at_.T, t ∈ Tx x := fun t htT => by
        obtain ⟨_, y, hyA, hyt⟩ := (mem_bdy_iff C.G C.at_.A t).mp ((C.at_.hbdyA t).mpr htT)
        by_cases hyx : y = x
        · exact (mem_nbrsIn_iff C.G x C.at_.T t).mpr ⟨htT, hyx ▸ hyt⟩
        · have hu := hTx_union_le x hxA y hyA (Ne.symm hyx)
          have hsub_x : ∀ w ∈ Tx x, w ∈ unionL (Tx x) (Tx y) := fun w hw => (mem_unionL_iff _ _ w).mpr (.inl hw)
          have hlen_x : (Tx x).length = (unionL (Tx x) (Tx y)).length :=
            Nat.le_antisymm (nodup_len_le_of_subset (nbrsIn_nodup C.G x C.at_.T) hsub_x) (by omega)
          exact (nodup_sub_eq_iff (nbrsIn_nodup C.G x C.at_.T) (unionL_nodup _ _) hsub_x hlen_x t).mpr
            ((mem_unionL_iff _ _ t).mpr (.inr ((mem_nbrsIn_iff C.G y C.at_.T t).mpr ⟨htT, hyt⟩)))
      have hle := nodup_len_le_of_subset C.at_.hTcut.1 hT_sub
      rw [C.at_.hTlen] at hle
      obtain ⟨y, hym⟩ := List.exists_mem_of_ne_nil (C.at_.A.erase x) (fun h => by
        have := List.length_erase_of_mem hxA; rw [h] at this; simp at this; omega)
      have hne_xy : x ≠ y := fun e => by subst e; exact List.Nodup.not_mem_erase C.at_.hAn hym
      have hu := hTx_union_le x hxA y (List.mem_of_mem_erase hym) hne_xy
      have hsub_x := nodup_len_le_of_subset (nbrsIn_nodup C.G x C.at_.T) (fun w hw => (mem_unionL_iff (Tx x) (Tx y) w).mpr (.inl hw))
      change (Tx x).length ≤ (unionL (Tx x) (Tx y)).length at hsub_x
      have := C.hk4; have := C.at_.hTlen; have := hj_le; dsimp [j, Ctx.n0] at *; omega
    -- Build the common core J of size j - 1
    obtain ⟨x1, hx1A⟩ := List.exists_mem_of_ne_nil C.at_.A C.at_.hAne
    have hU_lt : (Tx x1).length < C.at_.T.length := by rw [hTx_eq x1 hx1A, C.at_.hTlen]; have := C.hk4; omega
    obtain ⟨t0, ht0T, ht0_nU⟩ : ∃ t0 ∈ C.at_.T, t0 ∉ Tx x1 := Classical.byContradiction (fun hno => by
      have := nodup_len_le_of_subset C.at_.hTcut.1 (fun t ht => Classical.byContradiction (fun hn => hno ⟨t, ht, hn⟩)); omega)
    obtain ⟨_, x2, hx2A, hx2t0⟩ := (mem_bdy_iff C.G C.at_.A t0).mp ((C.at_.hbdyA t0).mpr ht0T)
    have hne12 : x1 ≠ x2 := fun e => ht0_nU ((mem_nbrsIn_iff C.G x1 C.at_.T t0).mpr ⟨ht0T, e ▸ hx2t0⟩)
    let U := Tx x1
    let V := Tx x2
    let J := interL U V
    have hUlen : U.length = j := hTx_eq x1 hx1A
    have hVlen : V.length = j := hTx_eq x2 hx2A
    have ht0V : t0 ∈ V := (mem_nbrsIn_iff C.G x2 C.at_.T t0).mpr ⟨ht0T, hx2t0⟩
    have hUV_len : (unionL U V).length = j + 1 := by
      have h1 := hTx_union_le x1 hx1A x2 hx2A hne12
      have h2 := nodup_len_lt_of_ssubset (ys := unionL U V) (nbrsIn_nodup C.G x1 C.at_.T)
        (fun w hw => (mem_unionL_iff U V w).mpr (.inl hw))
        ((mem_unionL_iff U V t0).mpr (.inr ht0V)) ht0_nU
      change (unionL U V).length ≤ j + 1 at h1
      change U.length < (unionL U V).length at h2
      omega
    have hJ_len : J.length = j - 1 := by
      have h1 := union_add_inter_nodup (nbrsIn_nodup C.G x1 C.at_.T) (nbrsIn_nodup C.G x2 C.at_.T)
      change (unionL U V).length + J.length = U.length + V.length at h1; omega
    have hJ_sub_T : ∀ t ∈ J, t ∈ C.at_.T := fun t ht => ((mem_nbrsIn_iff C.G x1 C.at_.T t).mp ((mem_interL_iff U V t).mp ht).1).1
    have hsub_ext : ∀ (z : Fin n), z ∈ C.at_.A → ∀ w, w ∈ Tx z → w ∉ U → w ∉ V →
        (∀ t ∈ J, t ∈ Tx z) ∧ (∀ t ∈ Tx z, t ∈ J ∨ t = w) := by
      intro z hzA w hwz hwU hwV
      have hnz1 : z ≠ x1 := fun e => hwU (by dsimp [U]; rw [← e]; exact hwz)
      have hnz2 : z ≠ x2 := fun e => hwV (by dsimp [V]; rw [← e]; exact hwz)
      have heq_U : ∀ t ∈ Tx z, t ≠ w → t ∈ U := fun t htz htw => Classical.byContradiction (fun htU => by
        have h1 := hTx_union_le z hzA x1 hx1A hnz1
        have hle := nodup_len_le_of_subset (ys := unionL (Tx z) U)
          (List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with h1 | h'; exact htw h1; exact htU h',
           List.nodup_cons.mpr ⟨hwU, nbrsIn_nodup C.G x1 C.at_.T⟩⟩)
          (fun q hq => by rcases List.mem_cons.mp hq with h1 | hq'; rw [h1]; exact (mem_unionL_iff _ _ _).mpr (.inl htz); rcases List.mem_cons.mp hq' with h2 | hq''; rw [h2]; exact (mem_unionL_iff _ _ _).mpr (.inl hwz); exact (mem_unionL_iff _ _ _).mpr (.inr hq''))
        change (t :: w :: U).length ≤ (unionL (Tx z) U).length at hle
        change (unionL (Tx z) U).length ≤ j + 1 at h1
        simp only [List.length_cons, hUlen] at hle; omega)
      have heq_V : ∀ t ∈ Tx z, t ≠ w → t ∈ V := fun t htz htw => Classical.byContradiction (fun htV => by
        have h1 := hTx_union_le z hzA x2 hx2A hnz2
        have hle := nodup_len_le_of_subset (ys := unionL (Tx z) V)
          (List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with h1 | h'; exact htw h1; exact htV h',
           List.nodup_cons.mpr ⟨hwV, nbrsIn_nodup C.G x2 C.at_.T⟩⟩)
          (fun q hq => by rcases List.mem_cons.mp hq with h1 | hq'; rw [h1]; exact (mem_unionL_iff _ _ _).mpr (.inl htz); rcases List.mem_cons.mp hq' with h2 | hq''; rw [h2]; exact (mem_unionL_iff _ _ _).mpr (.inl hwz); exact (mem_unionL_iff _ _ _).mpr (.inr hq''))
        change (t :: w :: V).length ≤ (unionL (Tx z) V).length at hle
        change (unionL (Tx z) V).length ≤ j + 1 at h1
        simp only [List.length_cons, hVlen] at hle; omega)
      have hsubJ : ∀ t ∈ (Tx z).erase w, t ∈ J := fun t ht => by
        have htw : t ≠ w := fun e => by subst e; exact List.Nodup.not_mem_erase (nbrsIn_nodup C.G z C.at_.T) ht
        have htz := List.mem_of_mem_erase ht
        exact (mem_interL_iff U V t).mpr ⟨heq_U t htz htw, heq_V t htz htw⟩
      have hl_er : ((Tx z).erase w).length = j - 1 := by rw [List.length_erase_of_mem hwz, hTx_eq z hzA]
      have hiff := nodup_sub_eq_iff ((nbrsIn_nodup C.G z C.at_.T).erase w) (interL_nodup U V) hsubJ (by rw [hl_er, hJ_len])
      exact ⟨fun t ht => List.mem_of_mem_erase ((hiff t).mpr ht),
             fun t ht => by by_cases e : t = w; exact .inr e; exact .inl ((hiff t).mp ((List.mem_erase_of_ne e).mpr ht))⟩
    obtain ⟨w0, hw0T, hw0_nUV⟩ : ∃ w0 ∈ C.at_.T, w0 ∉ unionL U V := Classical.byContradiction (fun hno => by
      have hle := nodup_len_le_of_subset C.at_.hTcut.1 (fun t ht => Classical.byContradiction (fun hn => hno ⟨t, ht, hn⟩))
      rw [C.at_.hTlen] at hle; have := C.hk4; omega)
    obtain ⟨_, y0, hy0A, hy0w0⟩ := (mem_bdy_iff C.G C.at_.A w0).mp ((C.at_.hbdyA w0).mpr hw0T)
    have hw0_nU : w0 ∉ U := fun h => hw0_nUV ((mem_unionL_iff U V w0).mpr (.inl h))
    have hw0_nV : w0 ∉ V := fun h => hw0_nUV ((mem_unionL_iff U V w0).mpr (.inr h))
    obtain ⟨hJ_in_y0, hy0_sub⟩ := hsub_ext y0 hy0A w0 ((mem_nbrsIn_iff C.G y0 C.at_.T w0).mpr ⟨hw0T, hy0w0⟩) hw0_nU hw0_nV
    have hJ_in_all : ∀ z ∈ C.at_.A, ∀ t ∈ J, t ∈ Tx z := fun z hzA t htJ => by
      by_cases hsubUV : ∀ w ∈ Tx z, w ∈ unionL U V
      · have hw0_nz : w0 ∉ Tx z := fun h => hw0_nUV (hsubUV w0 h)
        have hnyz : y0 ≠ z := fun e => hw0_nz (e ▸ (mem_nbrsIn_iff C.G y0 C.at_.T w0).mpr ⟨hw0T, hy0w0⟩)
        have h1 := hTx_union_le y0 hy0A z hzA hnyz
        apply Classical.byContradiction; intro htnz
        have hle := nodup_len_le_of_subset (ys := unionL (Tx y0) (Tx z))
          (List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with h1 | h'; exact hw0_nU (h1 ▸ ((mem_interL_iff U V t).mp htJ).1); exact htnz h',
           List.nodup_cons.mpr ⟨hw0_nz, nbrsIn_nodup C.G z C.at_.T⟩⟩)
          (fun q hq => by
            rcases List.mem_cons.mp hq with h1 | hq'; rw [h1]; exact (mem_unionL_iff _ _ _).mpr (.inl (hJ_in_y0 t htJ))
            rcases List.mem_cons.mp hq' with h2 | hq''; rw [h2]; exact (mem_unionL_iff _ _ _).mpr (.inl ((mem_nbrsIn_iff C.G y0 C.at_.T w0).mpr ⟨hw0T, hy0w0⟩))
            exact (mem_unionL_iff _ _ _).mpr (.inr hq''))
        simp [hTx_eq z hzA] at hle; omega
      · obtain ⟨w, hwz, hwnUV⟩ : ∃ w ∈ Tx z, w ∉ unionL U V := Classical.byContradiction (fun hno =>
          hsubUV (fun w hw => Classical.byContradiction (fun hn => hno ⟨w, hw, hn⟩)))
        exact (hsub_ext z hzA w hwz (fun h => hwnUV ((mem_unionL_iff U V w).mpr (.inl h)))
          (fun h => hwnUV ((mem_unionL_iff U V w).mpr (.inr h)))).1 t htJ
    have hTx_eq_Js : ∀ z ∈ C.at_.A, ∀ s ∈ C.at_.T, s ∉ J → C.G z s → ∀ t ∈ Tx z, t ∈ J ∨ t = s := by
      intro z hzA s hsT hsJ hzs t htz
      by_cases htJ : t ∈ J; · exact .inl htJ
      · right; apply Classical.byContradiction; intro hts
        have hle := nodup_len_le_of_subset (ys := Tx z)
          (List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with h1 | h'; exact hts h1; exact htJ h',
           List.nodup_cons.mpr ⟨hsJ, interL_nodup U V⟩⟩)
          (fun q hq => by
            rcases List.mem_cons.mp hq with h1 | hq'; rw [h1]; exact htz
            rcases List.mem_cons.mp hq' with h2 | hq''; rw [h2]; exact (mem_nbrsIn_iff C.G z C.at_.T s).mpr ⟨hsT, hzs⟩
            exact hJ_in_all z hzA q hq'')
        simp [hTx_eq z hzA, hJ_len] at hle; omega
    -- Now pair witness on x w0 where x ∈ N_A(w0)
    have hw0_nJ : w0 ∉ J := fun h => hw0_nU ((mem_interL_iff U V w0).mp h).1
    obtain ⟨wt, hU1, hV1, _⟩ := pair_of_inc C hy0A hy0w0
    obtain ⟨_, _, hpair, _, _⟩ := witness_pair C.hs C.hcf C.hp1 C.ht C.hmin C.hδ hy0w0 wt hU1 hV1
    let W := pairW C.G y0 w0
    let Q := W.filter (fun z => wt.Ds.all (fun D => !D.any (fun r => adjB C.G z r)))
    let G0 := nbrsIn C.G w0 C.at_.A
    have hQ_ge : G0.length - 1 ≤ Q.length := by
      have hsub : ∀ z ∈ G0.erase y0, z ∈ Q := fun z hz => by
        have hzy0 : z ≠ y0 := fun e => by subst e; exact List.Nodup.not_mem_erase (nbrsIn_nodup C.G w0 C.at_.A) hz
        obtain ⟨hzA, hw0z⟩ := (mem_nbrsIn_iff C.G w0 C.at_.A z).mp (List.mem_of_mem_erase hz)
        have hzW : z ∈ W := (mem_pairW_iff C.G y0 w0 z).mpr ⟨.inr hw0z, hzy0, fun e => C.at_.hAT_disj z hzA (e ▸ hw0T)⟩
        refine List.mem_filter.mpr ⟨hzW, List.all_eq_true.mpr (fun D hD => ?_)⟩
        cases hh : D.any (fun r => adjB C.G z r)
        · rfl
        · exfalso; rcases List.any_eq_true.mp hh with ⟨r, hrD, hzr⟩
          have hzr' := (adjB_iff C.G z r).mp hzr
          rcases C.at_.hcov r with hrA | hrB | hrT
          · by_cases e : r = y0
            · exact wt.hDs_U D hD y0 (e ▸ hrD) wt.huU
            · exact wt.hDs_noE_U D hD r hrD y0 wt.huU (C.hs.2 _ _ (hA_cliq y0 hy0A r hrA (Ne.symm e)))
          · exact C.at_.hAB_noE z hzA r hrB hzr'
          · rcases hTx_eq_Js z hzA w0 hw0T hw0_nJ (C.hs.2 _ _ hw0z) r ((mem_nbrsIn_iff C.G z C.at_.T r).mpr ⟨hrT, hzr'⟩) with hrJ | hre
            · exact wt.hDs_noE_U D hD r hrD y0 wt.huU (C.hs.2 _ _ ((mem_nbrsIn_iff C.G y0 C.at_.T r).mp (hJ_in_all y0 hy0A r hrJ)).2)
            · exact wt.hDs_V D hD w0 (hre ▸ hrD) wt.hvV
      have hle := nodup_len_le_of_subset ((nbrsIn_nodup C.G w0 C.at_.A).erase y0) hsub
      have hy0G : y0 ∈ G0 := (mem_nbrsIn_iff C.G w0 C.at_.A y0).mpr ⟨hy0A, C.hs.2 _ _ hy0w0⟩
      rwa [List.length_erase_of_mem hy0G] at hle
    have hW_ge : (nbrs C.G w0).length - 1 + (C.at_.A.length - G0.length) ≤ W.length := by
      let L1 := (nbrs C.G w0).erase y0
      let L2 := diffL C.at_.A G0
      have hnd : (L1 ++ L2).Nodup := List.nodup_append.mpr ⟨(nbrs_nodup C.G w0).erase y0, diffL_nodup _ _, fun z hz w hw e => by
        subst e; obtain ⟨hzA, _⟩ := (mem_diffL_iff _ _ z).mp hw
        have hw0z := (mem_nbrs_iff C.G w0 z).mp (List.mem_of_mem_erase hz)
        exact ((mem_diffL_iff _ _ z).mp hw).2 ((mem_nbrsIn_iff C.G w0 C.at_.A z).mpr ⟨hzA, hw0z⟩)⟩
      have hsub : ∀ z ∈ L1 ++ L2, z ∈ W := fun z hz => by
        rcases List.mem_append.mp hz with h1 | h2
        · have hne : z ≠ y0 := fun e => by subst e; exact List.Nodup.not_mem_erase (nbrs_nodup C.G w0) h1
          have hw0z := (mem_nbrs_iff C.G w0 z).mp (List.mem_of_mem_erase h1)
          exact (mem_pairW_iff C.G y0 w0 z).mpr ⟨.inr hw0z, hne, fun e => C.hs.1 w0 (e ▸ hw0z)⟩
        · obtain ⟨hzA, hz_nG⟩ := (mem_diffL_iff _ _ z).mp h2
          have hne : z ≠ y0 := fun e => hz_nG (e ▸ (mem_nbrsIn_iff C.G w0 C.at_.A y0).mpr ⟨hy0A, C.hs.2 _ _ hy0w0⟩)
          exact (mem_pairW_iff C.G y0 w0 z).mpr ⟨.inl (hA_cliq y0 hy0A z hzA hne.symm), hne, fun e => C.at_.hAT_disj z hzA (e ▸ hw0T)⟩
      have hle := nodup_len_le_of_subset hnd hsub
      have hy0N : y0 ∈ nbrs C.G w0 := (mem_nbrs_iff C.G w0 y0).mpr (C.hs.2 _ _ hy0w0)
      have hda := diff_add_inter_nodup (A := C.at_.A) (B := G0) C.at_.hAn
      have hie : (interL C.at_.A G0).length = G0.length :=
        nodup_len_eq_of_iff (interL_nodup C.at_.A G0) (nbrsIn_nodup C.G w0 C.at_.A)
          (fun z => by simp only [mem_interL_iff]; exact ⟨fun h => h.2, fun h => ⟨((mem_nbrsIn_iff C.G w0 C.at_.A z).mp h).1, h⟩⟩)
      rw [List.length_append, List.length_erase_of_mem hy0N] at hle
      change L2.length + (interL C.at_.A G0).length = C.at_.A.length at hda
      omega
    have hg_ge1 : 1 ≤ G0.length := List.length_pos_of_mem ((mem_nbrsIn_iff C.G w0 C.at_.A y0).mpr ⟨hy0A, C.hs.2 _ _ hy0w0⟩)
    have hg_le_a : G0.length ≤ C.at_.A.length := nodup_len_le_of_subset (nbrsIn_nodup C.G w0 C.at_.A) (fun z hz => ((mem_nbrsIn_iff C.G w0 C.at_.A z).mp hz).1)
    have := C.nbrs_ge w0
    have hpair' : W.length + Q.length ≤ C.k + 2 * C.p0 := Nat.le_trans (Nat.le_add_right _ _) hpair
    have := C.hk4; omega

/-- Section 6: exclude `2 <= c <= p0`. -/
private theorem case_c_ge_2 (C : Ctx n) (me : MaxEdge C) (hc2 : 2 ≤ me.c) : False := by
  have hp2 : 2 ≤ C.p0 := by have := me.hc_le_p; omega
  let c := me.c
  let u := me.u
  let v := me.v
  let P := unionL (cNbrs C.G u) (cNbrs C.G v)
  let W := pairW C.G u v
  let R := C.p0 + 1 - c
  obtain ⟨wt, hU1, hV1, _⟩ := pair_of_inc C me.huA me.huv
  obtain ⟨hD_ge1, hW_sub_S, hpair, _, hWN⟩ := witness_pair C.hs C.hcf C.hp1 C.ht C.hmin C.hδ me.huv wt hU1 hV1
  let Q := W.filter (fun z => wt.Ds.all (fun D => !D.any (fun r => adjB C.G z r)))
  have hW_eq : W.length = C.k + C.p0 - 1 + c := by
    have h1 := C.edge_cNbrs_eq me.huv
    have h2 := me.hP_eq
    change W.length + 2 = P.length at h1
    change P.length = C.n0 + c at h2
    dsimp [Ctx.n0] at h2
    omega
  have hW_gt : C.k + C.p0 < W.length := by have := C.hk4; omega
  have hR_bound : Q.length + (wt.Ds.map (fun D => (bdy C.G D).length - C.k)).sum ≤ R := by
    have hp : W.length + Q.length + (wt.Ds.map (fun D => (bdy C.G D).length - C.k)).sum ≤ C.k + 2 * C.p0 := hpair
    have := me.hc_le_p; dsimp [R]; omega
  have hP_iff : ∀ w, w ∈ P ↔ w ∈ W ∨ w = u ∨ w = v := fun w => by
    simp only [P, W, mem_unionL_iff, mem_cNbrs_iff, mem_pairW_iff]
    constructor
    · rintro ((rfl | h1) | (rfl | h2))
      · exact .inr (.inl rfl)
      · by_cases hwv : w = v; exact .inr (.inr hwv); exact .inl ⟨.inl h1, fun e => C.hs.1 u (e ▸ h1), hwv⟩
      · exact .inr (.inr rfl)
      · by_cases hwu : w = u; exact .inr (.inl hwu); exact .inl ⟨.inr h2, hwu, fun e => C.hs.1 v (e ▸ h2)⟩
    · rintro (⟨h1 | h2, _, _⟩ | rfl | rfl)
      · exact .inl (.inr h1)
      · exact .inr (.inr h2)
      · exact .inl (.inl rfl)
      · exact .inr (.inl rfl)
  -- Each z ∈ W ∩ A has at most c neighbors outside P
  have hallow : ∀ z ∈ interL W C.at_.A, (diffL (cNbrs C.G z) P).length ≤ c := fun z hz => by
    obtain ⟨hzW, hzA⟩ := (mem_interL_iff W C.at_.A z).mp hz
    obtain ⟨huz | hvz, _, _⟩ := (mem_pairW_iff C.G u v z).mp hzW
    · have hsub : ∀ w ∈ diffL (cNbrs C.G z) P, w ∈ diffL (cNbrs C.G z) (cNbrs C.G u) := fun w hw => by
        obtain ⟨h1, h2⟩ := (mem_diffL_iff _ _ w).mp hw
        exact (mem_diffL_iff _ _ w).mpr ⟨h1, fun h => h2 ((mem_unionL_iff _ _ w).mpr (.inl h))⟩
      have hle := nodup_len_le_of_subset (diffL_nodup _ _) hsub
      exact Nat.le_trans hle (me.hdiff_le z hzA u me.huA (C.hs.2 _ _ huz))
    · have hsub : ∀ w ∈ diffL (cNbrs C.G z) P, w ∈ diffL (cNbrs C.G z) (cNbrs C.G v) := fun w hw => by
        obtain ⟨h1, h2⟩ := (mem_diffL_iff _ _ w).mp hw
        exact (mem_diffL_iff _ _ w).mpr ⟨h1, fun h => h2 ((mem_unionL_iff _ _ w).mpr (.inr h))⟩
      have hle := nodup_len_le_of_subset (diffL_nodup _ _) hsub
      exact Nat.le_trans hle (me.hdiff_le z hzA v me.hvA (C.hs.2 _ _ hvz))
  -- Define L, X_D, H_D, r_D
  let L := C.n0 - 2 * c
  let XD (D : List (Fin n)) := (interL W C.at_.A).filter (fun z => D.any (fun r => adjB C.G z r))
  let HD (D : List (Fin n)) := D.filter (fun w => (XD D).any (fun z => adjB C.G z w))
  let rD (D : List (Fin n)) := (bdy C.G D).length - C.k
  have hD_bdy_ge : ∀ D ∈ wt.Ds, C.k ≤ (bdy C.G D).length := fun D hD =>
    cut_bdy_ge_k C.hs C.hmin (wt.hDs_ne D hD) (fun h => wt.hDs_U D hD u h wt.huU)
      (fun h => wt.hU_S u wt.huU (wt.hbdyD D hD u h))
  have hL_ge : C.p0 + 2 ≤ L := by dsimp [L, Ctx.n0]; have := C.hk_par; have := me.hc_le_p; omega
  have hXD_sub_bdy : ∀ D ∈ wt.Ds, ∀ z ∈ XD D, z ∈ bdy C.G D := fun D hD z hz => by
    have ⟨hzWA, hhit⟩ := List.mem_filter.mp hz
    rcases List.any_eq_true.mp hhit with ⟨r, hrD, hzr⟩
    exact (mem_bdy_iff C.G D z).mpr ⟨fun h => wt.hDs_S D hD z h (hW_sub_S z ((mem_interL_iff W C.at_.A z).mp hzWA).1),
      r, hrD, C.hs.2 _ _ ((adjB_iff C.G z r).mp hzr)⟩
  have hXD_le_k1 : ∀ D ∈ wt.Ds, (XD D).length ≤ C.k - 1 := fun D hD => by
    have hsub : ∀ z ∈ XD D, z ∈ interL W (bdy C.G D) := fun z hz =>
      (mem_interL_iff W (bdy C.G D) z).mpr ⟨((mem_interL_iff W C.at_.A z).mp (List.mem_filter.mp hz).1).1, hXD_sub_bdy D hD z hz⟩
    exact Nat.le_trans (nodup_len_le_of_subset ((interL_nodup W C.at_.A).filter _) hsub) (hWN hW_gt D hD)
  -- For any y ∈ D ∩ A, N(y) ∩ XD D has size >= L
  have hny_XD : ∀ D ∈ wt.Ds, ∀ y ∈ interL D C.at_.A, L ≤ ((XD D).filter (fun z => adjB C.G z y)).length := by
    intro D hD y hy
    obtain ⟨hyD, hyA⟩ := (mem_interL_iff D C.at_.A y).mp hy
    have hnu : ¬ C.G u y := fun h => wt.hDs_noE_U D hD y hyD u wt.huU (C.hs.2 _ _ h)
    have hne : u ≠ y := fun e => wt.hDs_U D hD u (e ▸ hyD) wt.huU
    obtain ⟨hinter, hmemA⟩ := me.hL_inter u me.huA y hyA hne hnu
    have hsub : ∀ w ∈ interL (cNbrs C.G u) (cNbrs C.G y), w ∈ (XD D).filter (fun z => adjB C.G z y) := fun w hw => by
      obtain ⟨hwA, hwu, hwy⟩ := hmemA w hw
      obtain ⟨h1, h2⟩ := (mem_interL_iff _ _ w).mp hw
      have huw : C.G u w := ((mem_cNbrs_iff C.G u w).mp h1).resolve_left hwu
      have hyw : C.G y w := ((mem_cNbrs_iff C.G y w).mp h2).resolve_left hwy
      have hwv : w ≠ v := fun e => wt.hDs_noE_V D hD y hyD v wt.hvV (e ▸ hyw)
      have hwW : w ∈ W := (mem_pairW_iff C.G u v w).mpr ⟨.inl huw, hwu, hwv⟩
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(mem_interL_iff W C.at_.A w).mpr ⟨hwW, hwA⟩,
        List.any_eq_true.mpr ⟨y, hyD, (adjB_iff C.G w y).mpr (C.hs.2 _ _ hyw)⟩⟩, (adjB_iff C.G w y).mpr (C.hs.2 _ _ hyw)⟩
    exact Nat.le_trans hinter (nodup_len_le_of_subset (interL_nodup _ _) hsub)
  -- Double count eq:double: |D ∩ A| * L <= c * |XD D|
  have hdouble : ∀ D ∈ wt.Ds, (interL D C.at_.A).length * L ≤ c * (XD D).length := fun D hD => by
    have hlo : (interL D C.at_.A).length * L ≤
        ((interL D C.at_.A).map (fun y => ((XD D).filter (fun z => adjB C.G z y)).length)).sum := by
      rw [Nat.mul_comm, ← sum_map_const (xs := interL D C.at_.A) L]
      exact sum_map_le _ _ (hny_XD D hD)
    have hdc := double_count_bip (L := XD D) (R := interL D C.at_.A) (fun z y => adjB C.G z y)
    have hhi : ((XD D).map (fun z => ((interL D C.at_.A).filter (fun y => adjB C.G z y)).length)).sum ≤ c * (XD D).length := by
      rw [← sum_map_const (xs := XD D) c]
      refine sum_map_le _ _ (fun z hz => ?_)
      have hzWA := (List.mem_filter.mp hz).1
      have hsub : ∀ y ∈ (interL D C.at_.A).filter (fun y => adjB C.G z y), y ∈ diffL (cNbrs C.G z) P := fun y hy => by
        obtain ⟨hyDA, hzy⟩ := List.mem_filter.mp hy
        have hyD := ((mem_interL_iff D C.at_.A y).mp hyDA).1
        refine (mem_diffL_iff _ _ y).mpr ⟨(mem_cNbrs_iff C.G z y).mpr (.inr ((adjB_iff C.G z y).mp hzy)), fun hp => ?_⟩
        rcases (hP_iff y).mp hp with hw | rfl | rfl
        · exact wt.hDs_S D hD y hyD (hW_sub_S y hw)
        · exact wt.hDs_U D hD u hyD wt.huU
        · exact wt.hDs_V D hD v hyD wt.hvV
      exact Nat.le_trans (nodup_len_le_of_subset ((interL_nodup D C.at_.A).filter _) hsub) (hallow z hzWA)
    omega
  have hnoE_Ds : ∀ D1 ∈ wt.Ds, ∀ D2 ∈ wt.Ds, D1 ≠ D2 → ∀ a ∈ D1, ∀ b ∈ D2, ¬ C.G a b := by
    intro D1 hD1 D2 hD2 hneD a ha b hb h
    obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp hD1
    obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp hD2
    by_cases hlt : i1.val < i2.val
    · have hp := List.pairwise_iff_getElem.mp wt.hDs_noE_D i1.val i2.val i1.isLt i2.isLt hlt
      rw [show wt.Ds[i1.val]'i1.isLt = D1 from hi1, show wt.Ds[i2.val]'i2.isLt = D2 from hi2] at hp
      exact hp a ha b hb h
    · have hgt : i2.val < i1.val := Classical.byContradiction (fun hge => hneD (by rw [← hi1, ← hi2]; exact congrArg wt.Ds.get (Fin.ext (by omega))))
      have hp := List.pairwise_iff_getElem.mp wt.hDs_noE_D i2.val i1.val i2.isLt i1.isLt hgt
      rw [show wt.Ds[i2.val]'i2.isLt = D2 from hi2, show wt.Ds[i1.val]'i1.isLt = D1 from hi1] at hp
      exact hp b hb a ha (C.hs.2 _ _ h)
  -- At most one D_i meets A
  have huniq_D : ∀ D1 ∈ wt.Ds, ∀ D2 ∈ wt.Ds, (interL D1 C.at_.A).length > 0 → (interL D2 C.at_.A).length > 0 → D1 = D2 := by
    intro D1 hD1 D2 hD2 hp1 hp2
    apply Classical.byContradiction; intro hneD
    obtain ⟨y1, hy1⟩ := List.exists_mem_of_ne_nil (interL D1 C.at_.A) (fun h => by rw [h] at hp1; simp at hp1)
    obtain ⟨y2, hy2⟩ := List.exists_mem_of_ne_nil (interL D2 C.at_.A) (fun h => by rw [h] at hp2; simp at hp2)
    obtain ⟨hy1D, hy1A⟩ := (mem_interL_iff D1 C.at_.A y1).mp hy1
    obtain ⟨hy2D, hy2A⟩ := (mem_interL_iff D2 C.at_.A y2).mp hy2
    have hny12 : ¬ C.G y1 y2 := hnoE_Ds D1 hD1 D2 hD2 hneD y1 hy1D y2 hy2D
    have hne12 : y1 ≠ y2 := fun e => hneD (pairwise_eq_of_mem wt.hDs_pw hD1 hD2 hy1D (e ▸ hy2D))
    obtain ⟨hinter, hmemA⟩ := me.hL_inter y1 hy1A y2 hy2A hne12 hny12
    have hsub_SW : ∀ w ∈ interL (cNbrs C.G y1) (cNbrs C.G y2), w ∈ diffL (bdy C.G D1) (XD D1) := fun w hw => by
      obtain ⟨_, hw1, hw2⟩ := hmemA w hw
      obtain ⟨h1, h2⟩ := (mem_interL_iff (cNbrs C.G y1) (cNbrs C.G y2) w).mp hw
      have h1w : C.G y1 w := ((mem_cNbrs_iff C.G y1 w).mp h1).resolve_left hw1
      have h2w : C.G y2 w := ((mem_cNbrs_iff C.G y2 w).mp h2).resolve_left hw2
      have hwb1 : w ∈ bdy C.G D1 := (mem_bdy_iff C.G D1 w).mpr
        ⟨fun hwD1 => hnoE_Ds D1 hD1 D2 hD2 hneD w hwD1 y2 hy2D (C.hs.2 _ _ h2w), y1, hy1D, h1w⟩
      have hwnW : w ∉ W := fun hwW => by
        obtain ⟨huv_w, _, _⟩ := (mem_pairW_iff C.G u v w).mp hwW
        obtain ⟨w0, hw0, hww0⟩ : ∃ w0, (w0 = u ∨ w0 = v) ∧ C.G w w0 :=
          huv_w.elim (fun h => ⟨u, .inl rfl, C.hs.2 _ _ h⟩) (fun h => ⟨v, .inr rfl, C.hs.2 _ _ h⟩)
        have hne_01 : w0 ≠ y1 := fun e => by rcases hw0 with h0 | h0; exact wt.hDs_U D1 hD1 w0 (e ▸ hy1D) (h0 ▸ wt.huU); exact wt.hDs_V D1 hD1 w0 (e ▸ hy1D) (h0 ▸ wt.hvV)
        have hne_02 : w0 ≠ y2 := fun e => by rcases hw0 with h0 | h0; exact wt.hDs_U D2 hD2 w0 (e ▸ hy2D) (h0 ▸ wt.huU); exact wt.hDs_V D2 hD2 w0 (e ▸ hy2D) (h0 ▸ wt.hvV)
        rcases C.hcf w w0 y1 y2 hne_01 hne_02 hne12 hww0 (C.hs.2 _ _ h1w) (C.hs.2 _ _ h2w) with h | h | h
        · rcases hw0 with h0 | h0; exact wt.hDs_noE_U D1 hD1 y1 hy1D w0 (h0 ▸ wt.huU) (C.hs.2 _ _ h); exact wt.hDs_noE_V D1 hD1 y1 hy1D w0 (h0 ▸ wt.hvV) (C.hs.2 _ _ h)
        · rcases hw0 with h0 | h0; exact wt.hDs_noE_U D2 hD2 y2 hy2D w0 (h0 ▸ wt.huU) (C.hs.2 _ _ h); exact wt.hDs_noE_V D2 hD2 y2 hy2D w0 (h0 ▸ wt.hvV) (C.hs.2 _ _ h)
        · exact hny12 h
      exact (mem_diffL_iff _ _ w).mpr ⟨hwb1, fun h => hwnW ((mem_interL_iff W C.at_.A w).mp (List.mem_filter.mp h).1).1⟩
    have hdisj_bdy : (XD D1).length + (diffL (bdy C.G D1) (XD D1)).length = (bdy C.G D1).length := by
      have h1 := diff_add_inter_nodup (A := bdy C.G D1) (B := XD D1) (bdy_nodup C.G D1)
      have h2 : (interL (bdy C.G D1) (XD D1)).length = (XD D1).length := nodup_len_eq_of_iff (interL_nodup (bdy C.G D1) (XD D1)) ((interL_nodup W C.at_.A).filter _)
        (fun z => by simp only [mem_interL_iff]; exact ⟨fun h => h.2, fun h => ⟨hXD_sub_bdy D1 hD1 z h, h⟩⟩)
      omega
    have hX1_ge : L ≤ (XD D1).length := by
      have h1 := hny_XD D1 hD1 y1 hy1
      have hle : ((XD D1).filter (fun z => adjB C.G z y1)).length ≤ (XD D1).length := nodup_len_le_of_subset (((interL_nodup W C.at_.A).filter _).filter _) (fun z hz => (List.mem_filter.mp hz).1)
      omega
    have hdiff_ge : L ≤ (diffL (bdy C.G D1) (XD D1)).length :=
      Nat.le_trans hinter (nodup_len_le_of_subset (interL_nodup _ _) hsub_SW)
    have hr1_le : rD D1 ≤ R := by
      have haux : ∀ (xs : List (List (Fin n))), D1 ∈ xs → rD D1 ≤ (xs.map rD).sum := fun xs hm => by
        induction xs with | nil => cases hm | cons a r ih => rcases List.mem_cons.mp hm with h1 | hr; rw [h1]; simp; simp only [List.map_cons, List.sum_cons]; have := ih hr; omega
      have h1 := haux wt.Ds hD1; change Q.length + (wt.Ds.map rD).sum ≤ R at hR_bound; omega
    have hbdy_le : (bdy C.G D1).length ≤ C.k + R := by have := hD_bdy_ge D1 hD1; dsimp [rD] at hr1_le; omega
    have := C.hk_par; have := me.hc_le_p; dsimp [L, R, Ctx.n0] at *; omega
  -- Lemma 6.1: |HD D| >= |XD D| - rD D
  have hlem_hi : ∀ D ∈ wt.Ds, (XD D).length ≤ (HD D).length + rD D := fun D hD => by
    have hsub_HD : ∀ w ∈ HD D, w ∈ D := fun w hw => (List.mem_filter.mp hw).1
    by_cases hrem : diffL D (HD D) = []
    · -- H_i = D_i
      have hHD_eq_D : (HD D).length = D.length := by
        have h1 := diff_add_inter_nodup (A := D) (B := HD D) (wt.hDs_n D hD)
        rw [hrem] at h1; simp at h1
        have h2 : (interL D (HD D)).length = (HD D).length := nodup_len_eq_of_iff (interL_nodup D (HD D)) ((wt.hDs_n D hD).filter _)
          (fun w => by simp only [mem_interL_iff]; exact ⟨fun h => h.2, fun h => ⟨hsub_HD w h, h⟩⟩)
        omega
      apply Classical.byContradiction; intro hlt
      have hlt_h : (HD D).length + rD D < (XD D).length := by omega
      let b := C.p0 + 1 - rD D
      have hr_le_R : rD D ≤ R := by
        have haux : ∀ (xs : List (List (Fin n))), D ∈ xs → rD D ≤ (xs.map rD).sum := fun xs hm => by
          induction xs with | nil => cases hm | cons a r ih => rcases List.mem_cons.mp hm with h1 | hr; rw [h1]; simp; simp only [List.map_cons, List.sum_cons]; have := ih hr; omega
        have h1 := haux wt.Ds hD; change Q.length + (wt.Ds.map rD).sum ≤ R at hR_bound; omega
      have hb_ge_c : c ≤ b := by have := me.hc_le_p; dsimp [b, R] at *; omega
      have hbdy_eq : (bdy C.G D).length = C.k + rD D := by have := hD_bdy_ge D hD; dsimp [rD]; omega
      have hXD_sub_b : ∀ z ∈ XD D, z ∈ bdy C.G D := hXD_sub_bdy D hD
      have hXD_len_lt : (XD D).length ≤ (bdy C.G D).length := nodup_len_le_of_subset ((interL_nodup W C.at_.A).filter _) hXD_sub_b
      have hrest_bdy : (diffL (bdy C.G D) (XD D)).length = C.k + rD D - (XD D).length := by
        have h1 := diff_add_inter_nodup (A := bdy C.G D) (B := XD D) (bdy_nodup C.G D)
        have h2 : (interL (bdy C.G D) (XD D)).length = (XD D).length := nodup_len_eq_of_iff (interL_nodup (bdy C.G D) (XD D)) ((interL_nodup W C.at_.A).filter _)
          (fun z => by simp only [mem_interL_iff]; exact ⟨fun h => h.2, fun h => ⟨hXD_sub_b z h, h⟩⟩)
        omega
      -- Every z ∈ D satisfies cNbrs z ⊆ D ∪ bdy D, so |D| >= b and |N(z) ∩ XD D| >= b + |XD D| - |HD D|
      have hz_cov : ∀ z ∈ D, ∀ w ∈ cNbrs C.G z, w ∈ D ++ bdy C.G D := fun z hz w hw => by
        rcases (mem_cNbrs_iff C.G z w).mp hw with rfl | hzw
        · exact List.mem_append.mpr (.inl hz)
        · by_cases hwD : w ∈ D
          · exact List.mem_append.mpr (.inl hwD)
          · exact List.mem_append.mpr (.inr ((mem_bdy_iff C.G D w).mpr ⟨hwD, z, hz, hzw⟩))
      have hz_XD : ∀ z ∈ D, b + (XD D).length - (HD D).length ≤ ((XD D).filter (fun x => adjB C.G x z)).length := by
        intro z hz
        have hsub : ∀ w ∈ cNbrs C.G z, w ∈ D ++ (diffL (bdy C.G D) (XD D) ++ (XD D).filter (fun x => adjB C.G x z)) := fun w hw => by
          rcases List.mem_append.mp (hz_cov z hz w hw) with hwD | hwb
          · exact List.mem_append.mpr (.inl hwD)
          · apply List.mem_append.mpr; right; apply List.mem_append.mpr
            by_cases hwX : w ∈ XD D
            · right; have hzw := ((mem_cNbrs_iff C.G z w).mp hw).resolve_left (fun e => ((mem_bdy_iff C.G D w).mp hwb).1 (e ▸ hz))
              exact List.mem_filter.mpr ⟨hwX, (adjB_iff C.G w z).mpr (C.hs.2 _ _ hzw)⟩
            · left; exact (mem_diffL_iff _ _ w).mpr ⟨hwb, hwX⟩
        have hle := nodup_len_le_of_subset (cNbrs_nodup C.G z) hsub
        rw [List.length_append, List.length_append, hrest_bdy, ← hHD_eq_D] at hle
        have := C.cNbrs_ge z; dsimp [b, Ctx.n0] at *; omega
      have hhi_XD : ((XD D).map (fun x => (D.filter (fun z => adjB C.G x z)).length)).sum ≤ c * (XD D).length := by
        rw [← sum_map_const (xs := XD D) c]
        refine sum_map_le _ _ (fun x hx => ?_)
        have hsub : ∀ z ∈ D.filter (fun z => adjB C.G x z), z ∈ diffL (cNbrs C.G x) P := fun z hz => by
          obtain ⟨hzD, hxz⟩ := List.mem_filter.mp hz
          refine (mem_diffL_iff _ _ z).mpr ⟨(mem_cNbrs_iff C.G x z).mpr (.inr ((adjB_iff C.G x z).mp hxz)), fun hp => ?_⟩
          rcases (hP_iff z).mp hp with hw | rfl | rfl
          · exact wt.hDs_S D hD z hzD (hW_sub_S z hw)
          · exact wt.hDs_U D hD u hzD wt.huU
          · exact wt.hDs_V D hD v hzD wt.hvV
        exact Nat.le_trans (nodup_len_le_of_subset ((wt.hDs_n D hD).filter _) hsub) (hallow x (List.mem_filter.mp hx).1)
      have hlo_D : (HD D).length * (b + (XD D).length - (HD D).length) ≤
          (D.map (fun z => ((XD D).filter (fun x => adjB C.G x z)).length)).sum := by
        rw [hHD_eq_D, Nat.mul_comm, ← sum_map_const (xs := D) _]
        have hstep := sum_map_le (xs := D) (fun _ => b + (XD D).length - (HD D).length)
          (fun z => ((XD D).filter (fun x => adjB C.G x z)).length) hz_XD
        rwa [hHD_eq_D] at hstep
      have hdc := double_count_bip (L := XD D) (R := D) (fun x z => adjB C.G x z)
      have hh_ge_b : b ≤ (HD D).length := by
        have h1 : C.n0 ≤ (D ++ bdy C.G D).length := by
          obtain ⟨z0, hz0⟩ := List.exists_mem_of_ne_nil D (wt.hDs_ne D hD)
          exact Nat.le_trans (C.cNbrs_ge z0) (nodup_len_le_of_subset (cNbrs_nodup C.G z0) (hz_cov z0 hz0))
        rw [List.length_append, hbdy_eq, ← hHD_eq_D] at h1; dsimp [b, Ctx.n0] at *; omega
      -- Algebraic identity: 0 >= (h - c)*(x - h) + h*(b - c) >= 0 forces h = b = c, r = R
      have hprod_le : (HD D).length * (b + (XD D).length - (HD D).length) ≤ c * (XD D).length := by omega
      have hident : (HD D).length * (b + (XD D).length - (HD D).length) =
          c * (XD D).length + ((HD D).length - c) * ((XD D).length - (HD D).length) + (HD D).length * (b - c) := by
        have h1 : b + (XD D).length - (HD D).length = b + ((XD D).length - (HD D).length) := by omega
        rw [h1]
        have h2 : (HD D).length = c + ((HD D).length - c) := by omega
        have h3 : (XD D).length = (HD D).length + ((XD D).length - (HD D).length) := by omega
        have h4 : b = c + (b - c) := by omega
        have h5 : (HD D).length * (b + ((XD D).length - (HD D).length)) =
            (HD D).length * b + (HD D).length * ((XD D).length - (HD D).length) := Nat.mul_add _ _ _
        have h6 : (HD D).length * b = (HD D).length * c + (HD D).length * (b - c) := by
          calc (HD D).length * b = (HD D).length * (c + (b - c)) := congrArg ((HD D).length * ·) h4
            _ = (HD D).length * c + (HD D).length * (b - c) := Nat.mul_add _ _ _
        have h7 : (HD D).length * ((XD D).length - (HD D).length) =
            c * ((XD D).length - (HD D).length) + ((HD D).length - c) * ((XD D).length - (HD D).length) := by
          calc (HD D).length * ((XD D).length - (HD D).length)
              = (c + ((HD D).length - c)) * ((XD D).length - (HD D).length) := congrArg (· * ((XD D).length - (HD D).length)) h2
            _ = c * ((XD D).length - (HD D).length) + ((HD D).length - c) * ((XD D).length - (HD D).length) := Nat.add_mul _ _ _
        have h8 : c * (XD D).length = c * (HD D).length + c * ((XD D).length - (HD D).length) := by
          calc c * (XD D).length = c * ((HD D).length + ((XD D).length - (HD D).length)) := congrArg (c * ·) h3
            _ = c * (HD D).length + c * ((XD D).length - (HD D).length) := Nat.mul_add _ _ _
        have hcomm : c * (HD D).length = (HD D).length * c := Nat.mul_comm _ _
        rw [h5, h6, h7, h8, hcomm]; omega
      have hh_eq_c : (HD D).length = c := by
        apply Classical.byContradiction; intro hne
        have : 1 ≤ ((HD D).length - c) * ((XD D).length - (HD D).length) := Nat.mul_pos (by omega) (by omega)
        omega
      have hb_eq_c : b = c := by
        apply Classical.byContradiction; intro hne
        have : 1 ≤ (HD D).length * (b - c) := Nat.mul_pos (by omega) (by omega)
        omega
      have hr_eq_R : rD D = R := by dsimp [b, R] at *; omega
      have hD_eq_c : D.length = c := by omega
      -- Every x ∈ XD D has exact degree c into D (all of D), exhausting its allowance outside P
      have hdeg_x_eq : ∀ x ∈ XD D, (D.filter (fun z => adjB C.G x z)).length = c := fun x hx => by
        have hle_all : ∀ x' ∈ XD D, (D.filter (fun z => adjB C.G x' z)).length ≤ c := fun x' hx' => by
          have hsub : ∀ z ∈ D.filter (fun z => adjB C.G x' z), z ∈ diffL (cNbrs C.G x') P := fun z hz => by
            obtain ⟨hzD, hxz⟩ := List.mem_filter.mp hz
            refine (mem_diffL_iff _ _ z).mpr ⟨(mem_cNbrs_iff C.G x' z).mpr (.inr ((adjB_iff C.G x' z).mp hxz)), fun hp => ?_⟩
            rcases (hP_iff z).mp hp with hw | rfl | rfl; exact wt.hDs_S D hD z hzD (hW_sub_S z hw); exact wt.hDs_U D hD u hzD wt.huU; exact wt.hDs_V D hD v hzD wt.hvV
          exact Nat.le_trans (nodup_len_le_of_subset ((wt.hDs_n D hD).filter _) hsub) (hallow x' (List.mem_filter.mp hx').1)
        apply Classical.byContradiction; intro hne
        have hlt_x : (D.filter (fun z => adjB C.G x z)).length ≤ c - 1 := by have := hle_all x hx; omega
        have hsum_lt : ((XD D).map (fun x' => (D.filter (fun z => adjB C.G x' z)).length)).sum < c * (XD D).length := by
          have h1 := sum_map_filter_split (xs := XD D) (fun x' => decide (x' = x)) (fun x' => (D.filter (fun z => adjB C.G x' z)).length)
          have hfx : ((XD D).filter (fun x' => decide (x' = x))).length = 1 :=
            nodup_len_eq_of_iff (((interL_nodup W C.at_.A).filter _).filter _) (by simp : ([x] : List (Fin n)).Nodup)
              (fun q => by simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact List.mem_filter.mp hx, h⟩⟩)
          have hfl : (XD D).filter (fun x' => decide (x' = x)) = [x] := by
            have := nodup_sub_eq_iff (((interL_nodup W C.at_.A).filter _).filter _) (by simp : ([x] : List (Fin n)).Nodup)
              (fun q hq => by simp [decide_eq_true_eq.mp (List.mem_filter.mp hq).2]) hfx
            cases hf : (XD D).filter (fun x' => decide (x' = x)) with
            | nil => rw [hf] at hfx; simp at hfx
            | cons a r =>
              cases r with
              | nil => have ha' : a = x := by simpa using (this a).mp (by change a ∈ (XD D).filter (fun x' => decide (x' = x)); rw [hf]; simp)
                       rw [ha']
              | cons _ _ => rw [hf] at hfx; simp at hfx
          have hrest_le : (((XD D).filter (fun x' => !decide (x' = x))).map (fun x' => (D.filter (fun z => adjB C.G x' z)).length)).sum ≤
              c * ((XD D).filter (fun x' => !decide (x' = x))).length := by
            rw [← sum_map_const c]; exact sum_map_le (xs := (XD D).filter (fun x' => !decide (x' = x))) _ _ (fun x' hx' => hle_all x' (List.mem_filter.mp hx').1)
          have hsplit_len := filter_len_add (xs := XD D) (fun x' => decide (x' = x))
          rw [hfl] at h1; rw [hfx] at hsplit_len; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1
          have hmul_eq : c * (XD D).length = c * 1 + c * ((XD D).filter (fun x' => !decide (x' = x))).length := by rw [← Nat.mul_add, hsplit_len]
          omega
        omega
      -- Every z ∈ D has cNbrs z = D ∪ bdy D
      have hz_full : ∀ z ∈ D, ∀ w, w ∈ cNbrs C.G z ↔ w ∈ D ++ bdy C.G D := fun z hz => by
        have hDB_n : (D ++ bdy C.G D).Nodup := List.nodup_append.mpr ⟨wt.hDs_n D hD, bdy_nodup C.G D, fun a ha b hb e => ((mem_bdy_iff C.G D a).mp (e ▸ hb)).1 ha⟩
        have hlen : (D ++ bdy C.G D).length = C.n0 := by rw [List.length_append, hD_eq_c, hbdy_eq]; dsimp [Ctx.n0, R] at *; omega
        have hge := C.cNbrs_ge z
        have hle := nodup_len_le_of_subset (cNbrs_nodup C.G z) (hz_cov z hz)
        exact nodup_sub_eq_iff (cNbrs_nodup C.G z) hDB_n (hz_cov z hz) (by omega)
      -- Every x ∈ XD D sees ALL of D and has NO neighbors outside P ∪ D
      have hx_all_D : ∀ x ∈ XD D, ∀ z ∈ D, C.G x z := fun x hx z hz => by
        have heq := hdeg_x_eq x hx
        have hiff := nodup_sub_eq_iff ((wt.hDs_n D hD).filter (fun w => adjB C.G x w)) (wt.hDs_n D hD) (fun w hw => (List.mem_filter.mp hw).1) (by omega)
        exact (adjB_iff C.G x z).mp (List.mem_filter.mp ((hiff z).mpr hz)).2
      have hx_no_out : ∀ x ∈ XD D, ∀ w, C.G x w → w ∈ P ∨ w ∈ D := fun x hx w hxw => by
        apply Classical.byContradiction; intro hnot
        have hwnP : w ∉ P := fun h => hnot (.inl h)
        have hwnD : w ∉ D := fun h => hnot (.inr h)
        have hsub : ∀ z ∈ w :: D, z ∈ diffL (cNbrs C.G x) P := fun z hz => by
          rcases List.mem_cons.mp hz with hzw | hzD
          · rw [hzw]; exact (mem_diffL_iff _ _ w).mpr ⟨(mem_cNbrs_iff C.G x w).mpr (.inr hxw), hwnP⟩
          · exact (mem_diffL_iff _ _ z).mpr ⟨(mem_cNbrs_iff C.G x z).mpr (.inr (hx_all_D x hx z hzD)), fun hp => by
              rcases (hP_iff z).mp hp with hw' | rfl | rfl; exact wt.hDs_S D hD z hzD (hW_sub_S z hw'); exact wt.hDs_U D hD u hzD wt.huU; exact wt.hDs_V D hD v hzD wt.hvV⟩
        have hle := nodup_len_le_of_subset (List.nodup_cons.mpr ⟨hwnD, wt.hDs_n D hD⟩) hsub
        have ha' := hallow x (List.mem_filter.mp hx).1; simp [hD_eq_c] at hle; omega
      -- Pair witness on edge x z (x ∈ XD D ⊆ A, z ∈ D) gives w' + q' >= k + 2*p0, marking x' ∈ (XD D \ {x}) ⊆ A
      obtain ⟨x, hxX⟩ := List.exists_mem_of_ne_nil (XD D) (fun h => by rw [h] at hlt_h; simp at hlt_h)
      obtain ⟨z, hzD⟩ := List.exists_mem_of_ne_nil D (wt.hDs_ne D hD)
      have hxA := ((mem_interL_iff W C.at_.A x).mp (List.mem_filter.mp hxX).1).2
      have hxz := hx_all_D x hxX z hzD
      obtain ⟨wt', hU1', hV1', _⟩ := pair_of_inc C hxA hxz
      obtain ⟨_, _, hpair', hmk', _⟩ := witness_pair C.hs C.hcf C.hp1 C.ht C.hmin C.hδ hxz wt' hU1' hV1'
      let W' := pairW C.G x z
      let Q' := W'.filter (fun q => wt'.Ds.all (fun E => !E.any (fun r => adjB C.G q r)))
      let bdy_out := diffL (bdy C.G D) W
      have hbo_ge : rD D + 1 ≤ bdy_out.length := by
        have h1 : bdy_out.length + (interL (bdy C.G D) W).length = (bdy C.G D).length :=
          diff_add_inter_nodup (A := bdy C.G D) (B := W) (bdy_nodup C.G D)
        have h2 : (interL (bdy C.G D) W).length = (interL W (bdy C.G D)).length :=
          nodup_len_eq_of_iff (interL_nodup (bdy C.G D) W) (interL_nodup W (bdy C.G D)) (fun q => by simp [mem_interL_iff, And.comm])
        have h3 : (interL W (bdy C.G D)).length ≤ C.k - 1 := hWN hW_gt D hD
        rw [h2] at h1
        have := C.hk4; have := hD_bdy_ge D hD; dsimp [rD]; omega
      have hW'_ge : C.k + C.p0 + rD D ≤ W'.length := by
        have hsub : ∀ q ∈ diffL (cNbrs C.G x) [x, z] ++ bdy_out, q ∈ unionL W' [] := fun q hq =>
          (mem_unionL_iff _ _ q).mpr (.inl (by
            rcases List.mem_append.mp hq with h1 | h2
            · obtain ⟨hcx, hnxz⟩ := (mem_diffL_iff _ _ q).mp h1
              have hxq := ((mem_cNbrs_iff C.G x q).mp hcx).resolve_left (fun e => hnxz (by simp [e]))
              exact (mem_pairW_iff C.G x z q).mpr ⟨.inl hxq, fun e => hnxz (by simp [e]), fun e => hnxz (by simp [e])⟩
            · obtain ⟨hqb, hqnW⟩ := (mem_diffL_iff _ _ q).mp h2
              have hzq := ((mem_cNbrs_iff C.G z q).mp ((hz_full z hzD q).mpr (List.mem_append.mpr (.inr hqb)))).resolve_left (fun e => ((mem_bdy_iff C.G D q).mp hqb).1 (e ▸ hzD))
              have hqx : q ≠ x := fun e => hqnW (e ▸ ((mem_interL_iff W C.at_.A x).mp (List.mem_filter.mp hxX).1).1)
              have hqz : q ≠ z := fun e => ((mem_bdy_iff C.G D q).mp hqb).1 (e ▸ hzD)
              exact (mem_pairW_iff C.G x z q).mpr ⟨.inr hzq, hqx, hqz⟩))
        have hnd : (diffL (cNbrs C.G x) [x, z] ++ bdy_out).Nodup := List.nodup_append.mpr ⟨diffL_nodup _ _, diffL_nodup _ _, fun q h1 q2 h2 e => by
          subst e; obtain ⟨hcx, hnxz⟩ := (mem_diffL_iff _ _ q).mp h1
          obtain ⟨hqb, hqnW⟩ := (mem_diffL_iff _ _ q).mp h2
          have hxq := ((mem_cNbrs_iff C.G x q).mp hcx).resolve_left (fun e' => hnxz (by simp [e']))
          rcases hx_no_out x hxX q hxq with hP | hD'
          · rcases (hP_iff q).mp hP with hW | rfl | rfl
            · exact hqnW hW
            · exact wt.hDs_noE_U D hD z hzD u wt.huU (((mem_cNbrs_iff C.G z u).mp ((hz_full z hzD u).mpr (List.mem_append.mpr (.inr hqb)))).resolve_left (fun e' => ((mem_bdy_iff C.G D u).mp hqb).1 (e'.symm ▸ hzD)))
            · exact wt.hDs_noE_V D hD z hzD v wt.hvV (((mem_cNbrs_iff C.G z v).mp ((hz_full z hzD v).mpr (List.mem_append.mpr (.inr hqb)))).resolve_left (fun e' => ((mem_bdy_iff C.G D v).mp hqb).1 (e'.symm ▸ hzD)))
          · exact ((mem_bdy_iff C.G D q).mp hqb).1 hD'⟩
        have hle := nodup_len_le_of_subset hnd hsub
        have hlen_cx : (diffL (cNbrs C.G x) [x, z]).length = (cNbrs C.G x).length - 2 := by
          have h1 := diff_add_inter_nodup (A := cNbrs C.G x) (B := [x, z]) (cNbrs_nodup C.G x)
          have hxz_ne : x ≠ z := fun e => C.hs.1 x (e ▸ hxz)
          have h2 := nodup_len_eq_of_iff (interL_nodup (cNbrs C.G x) [x, z]) (by simp [hxz_ne] : ([x, z] : List (Fin n)).Nodup)
            (fun q => by simp only [mem_interL_iff, List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => h.2, fun h => ⟨(mem_cNbrs_iff C.G x q).mpr (h.elim .inl (fun e => .inr (e ▸ hxz))), h⟩⟩)
          simp at h2; omega
        have hcx_ge := C.cNbrs_ge x
        have hux_eq : (unionL W' []).length = W'.length := nodup_len_eq_of_iff (unionL_nodup _ _) (pairW_nodup _ _ _) (fun q => by simp [mem_unionL_iff])
        rw [List.length_append, hlen_cx, hux_eq] at hle; dsimp [Ctx.n0] at hcx_ge; omega
      have hQ'_sub : ∀ z' ∈ D.erase z, z' ∈ Q' := fun z' hz' => by
        have hne_z : z' ≠ z := fun e => by subst e; exact List.Nodup.not_mem_erase (wt.hDs_n D hD) hz'
        have hz'D := List.mem_of_mem_erase hz'
        have hz'_nx : z' ≠ x := fun e => wt.hDs_S D hD x (e ▸ hz'D) (hW_sub_S x ((mem_interL_iff W C.at_.A x).mp (List.mem_filter.mp hxX).1).1)
        have hz'W' : z' ∈ W' := (mem_pairW_iff C.G x z z').mpr ⟨.inl (hx_all_D x hxX z' hz'D), hz'_nx, hne_z⟩
        refine List.mem_filter.mpr ⟨hz'W', List.all_eq_true.mpr (fun E hE => ?_)⟩
        cases hh : E.any (fun r => adjB C.G z' r)
        · rfl
        · exfalso; rcases List.any_eq_true.mp hh with ⟨r, hrE, hz'r⟩
          have hr_in := (hz_full z' hz'D r).mp ((mem_cNbrs_iff C.G z' r).mpr (.inr ((adjB_iff C.G z' r).mp hz'r)))
          have hr_cz := (hz_full z hzD r).mpr hr_in
          rcases (mem_cNbrs_iff C.G z r).mp hr_cz with hrz | hzr
          · exact wt'.hDs_V E hE z (hrz ▸ hrE) wt'.hvV
          · exact wt'.hDs_noE_V E hE r hrE z wt'.hvV (C.hs.2 _ _ hzr)
      have hQ'_ge : c - 1 ≤ Q'.length := by
        have hle := nodup_len_le_of_subset ((wt.hDs_n D hD).erase z) hQ'_sub
        rwa [List.length_erase_of_mem hzD, hD_eq_c] at hle
      change W'.length + Q'.length + _ ≤ C.k + 2 * C.p0 at hpair'
      have hsum_eq : W'.length + Q'.length = C.k + 2 * C.p0 := by dsimp [b] at hb_eq_c; omega
      have hQ'_eq : Q'.length = c - 1 := by dsimp [b] at hb_eq_c; omega
      have hQ'_iff : ∀ q, q ∈ Q' ↔ q ∈ D.erase z := fun q =>
        (nodup_sub_eq_iff ((wt.hDs_n D hD).erase z) ((pairW_nodup C.G x z).filter _) hQ'_sub (by rw [List.length_erase_of_mem hzD, hD_eq_c, hQ'_eq]) q).symm
      -- Pick x' ∈ XD D \ {x}; it is in (W' \ Q') ∩ A, hence marked!
      obtain ⟨x', hx'm⟩ := List.exists_mem_of_ne_nil ((XD D).erase x) (fun h => by
        have hl := List.length_erase_of_mem hxX; rw [h] at hl; simp at hl; omega)
      have hx'_nx : x' ≠ x := fun e => by subst e; exact List.Nodup.not_mem_erase ((interL_nodup W C.at_.A).filter _) hx'm
      have hx'X := List.mem_of_mem_erase hx'm
      have hx'A := ((mem_interL_iff W C.at_.A x').mp (List.mem_filter.mp hx'X).1).2
      have hx'_nz : x' ≠ z := fun e => wt.hDs_S D hD z hzD (e ▸ hW_sub_S x' ((mem_interL_iff W C.at_.A x').mp (List.mem_filter.mp hx'X).1).1)
      have hx'W' : x' ∈ W' := (mem_pairW_iff C.G x z x').mpr ⟨.inr (C.hs.2 _ _ (hx_all_D x' hx'X z hzD)), hx'_nx, hx'_nz⟩
      have hx'_nQ' : x' ∉ Q' := fun h => wt.hDs_S D hD x' (List.mem_of_mem_erase ((hQ'_iff x').mp h)) (hW_sub_S x' ((mem_interL_iff W C.at_.A x').mp (List.mem_filter.mp hx'X).1).1)
      exact A_unmarked C x' hx'A (hmk' hsum_eq x' hx'W' hx'_nQ')
    · -- D \ H_D is nonempty: H_D ∪ (bdy D \ XD D) separates D \ H_D from u
      obtain ⟨d0, hd0⟩ := List.exists_mem_of_ne_nil _ hrem
      obtain ⟨hd0D, hd0_nH⟩ := (mem_diffL_iff _ _ d0).mp hd0
      let S' := unionL (HD D) (diffL (bdy C.G D) (XD D))
      have hbdy_sub : ∀ w ∈ bdy C.G (diffL D (HD D)), w ∈ S' := fun w hw => by
        obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff C.G _ w).mp hw
        obtain ⟨hyD, hy_nH⟩ := (mem_diffL_iff _ _ y).mp hy
        apply (mem_unionL_iff _ _ w).mpr
        by_cases hwD : w ∈ D
        · left; exact Classical.byContradiction (fun hwnH => hwn ((mem_diffL_iff _ _ w).mpr ⟨hwD, hwnH⟩))
        · right; have hwb : w ∈ bdy C.G D := (mem_bdy_iff C.G D w).mpr ⟨hwD, y, hyD, hyw⟩
          refine (mem_diffL_iff _ _ w).mpr ⟨hwb, fun hwX => hy_nH ?_⟩
          exact List.mem_filter.mpr ⟨hyD, List.any_eq_true.mpr ⟨w, hwX, (adjB_iff C.G w y).mpr (C.hs.2 _ _ hyw)⟩⟩
      have hge := cut_bdy_ge_k C.hs C.hmin hrem
        (fun h => wt.hDs_U D hD u ((mem_diffL_iff _ _ u).mp h).1 wt.huU)
        (fun h => by
          rcases (mem_unionL_iff _ _ u).mp (hbdy_sub u h) with h1 | h2
          · exact wt.hDs_U D hD u (hsub_HD u h1) wt.huU
          · exact wt.hU_S u wt.huU (wt.hbdyD D hD u ((mem_diffL_iff _ _ u).mp h2).1))
      have hle_bdy := nodup_len_le_of_subset (bdy_nodup C.G (diffL D (HD D))) hbdy_sub
      have hS'_le : S'.length ≤ (HD D).length + (diffL (bdy C.G D) (XD D)).length := by
        have := union_add_inter_nodup (A := HD D) (B := diffL (bdy C.G D) (XD D)) ((wt.hDs_n D hD).filter _) (diffL_nodup _ _)
        change S'.length + _ = _ at this; omega
      have hrest : (XD D).length + (diffL (bdy C.G D) (XD D)).length = (bdy C.G D).length := by
        have h1 := diff_add_inter_nodup (A := bdy C.G D) (B := XD D) (bdy_nodup C.G D)
        have h2 : (interL (bdy C.G D) (XD D)).length = (XD D).length := nodup_len_eq_of_iff (interL_nodup (bdy C.G D) (XD D)) ((interL_nodup W C.at_.A).filter _)
          (fun z => by simp only [mem_interL_iff]; exact ⟨fun h => h.2, fun h => ⟨hXD_sub_bdy D hD z h, h⟩⟩)
        omega
      have := hD_bdy_ge D hD; dsimp [rD]; omega
  -- Sum eq:sumD: sum |D_i ∩ A| >= w - k - R = 2c - 2
  let TW := diffL C.at_.T W
  have hsum_XD : (wt.Ds.map (fun D => (XD D).length)).sum + Q.length ≥ (interL W C.at_.A).length := by
    have hsub : ∀ z ∈ interL W C.at_.A, z ∈ Q ++ wt.Ds.flatMap XD := fun z hz => by
      by_cases hzQ : z ∈ Q
      · exact List.mem_append.mpr (.inl hzQ)
      · apply List.mem_append.mpr; right; apply List.mem_flatMap.mpr
        have hex : ∃ D ∈ wt.Ds, D.any (fun r => adjB C.G z r) = true := Classical.byContradiction (fun hno =>
          hzQ (List.mem_filter.mpr ⟨((mem_interL_iff W C.at_.A z).mp hz).1, List.all_eq_true.mpr (fun D hD => by
            cases ha' : D.any (fun r => adjB C.G z r); rfl; exact False.elim (hno ⟨D, hD, ha'⟩))⟩))
        obtain ⟨D, hD, hhit⟩ := hex
        exact ⟨D, hD, List.mem_filter.mpr ⟨hz, hhit⟩⟩
    have hle := nodup_len_le_of_subset (interL_nodup W C.at_.A) hsub
    have hflat_len : ∀ (ds : List (List (Fin n))), (ds.flatMap XD).length ≤ (ds.map (fun D => (XD D).length)).sum := fun ds => by
      induction ds with | nil => simp | cons a r ih => simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega
    rw [List.length_append] at hle; have := hflat_len wt.Ds; omega
  have hsum_HD_le : (wt.Ds.map (fun D => (HD D).length)).sum ≤ (wt.Ds.map (fun D => (interL D C.at_.A).length)).sum + TW.length := by
    have hdisj_D : ∀ {ds : List (List (Fin n))}, ds.Pairwise (fun D1 D2 => ∀ x ∈ D1, x ∉ D2) →
        (ds.flatMap (fun D => interL (HD D) TW)).Nodup := fun {ds} hpw => by
      induction ds with
      | nil => simp
      | cons a r ih =>
        rw [List.pairwise_cons] at hpw
        refine List.nodup_append.mpr ⟨interL_nodup _ _, ih hpw.2, fun x hx y hy e => by
          subst e; obtain ⟨D, hDr, hxD⟩ := List.mem_flatMap.mp hy
          exact hpw.1 D hDr x (List.mem_filter.mp ((mem_interL_iff _ _ x).mp hx).1).1 (List.mem_filter.mp ((mem_interL_iff _ _ x).mp hxD).1).1⟩
    have hTW_sum : (wt.Ds.map (fun D => (interL (HD D) TW).length)).sum ≤ TW.length := by
      have hflat_eq : ∀ (ds : List (List (Fin n))), (ds.flatMap (fun D => interL (HD D) TW)).length = (ds.map (fun D => (interL (HD D) TW).length)).sum := fun ds => by
        induction ds with | nil => simp | cons a r ih => simp [List.flatMap_cons, List.length_append, ih]
      rw [← hflat_eq]
      exact nodup_len_le_of_subset (hdisj_D wt.hDs_pw) (fun x hx => by
        obtain ⟨D, _, hx'⟩ := List.mem_flatMap.mp hx; exact ((mem_interL_iff _ _ x).mp hx').2)
    have hsplit_D : ∀ D ∈ wt.Ds, (HD D).length ≤ (interL D C.at_.A).length + (interL (HD D) TW).length := fun D hD => by
      have hsub : ∀ w ∈ HD D, w ∈ interL D C.at_.A ++ interL (HD D) TW := fun w hw => by
        obtain ⟨hwD, hhit⟩ := List.mem_filter.mp hw
        rcases List.any_eq_true.mp hhit with ⟨x, hxX, hxw⟩
        have hxA := ((mem_interL_iff W C.at_.A x).mp (List.mem_filter.mp hxX).1).2
        rcases C.at_.hcov w with hwA | hwB | hwT
        · exact List.mem_append.mpr (.inl ((mem_interL_iff D C.at_.A w).mpr ⟨hwD, hwA⟩))
        · exact False.elim (C.at_.hAB_noE x hxA w hwB ((adjB_iff C.G x w).mp hxw))
        · exact List.mem_append.mpr (.inr ((mem_interL_iff (HD D) TW w).mpr ⟨hw, (mem_diffL_iff C.at_.T W w).mpr ⟨hwT, fun hwW => wt.hDs_S D hD w hwD (hW_sub_S w hwW)⟩⟩))
      have hle := nodup_len_le_of_subset ((wt.hDs_n D hD).filter _) hsub
      rwa [List.length_append] at hle
    have := sum_map_le (xs := wt.Ds) (fun D => (HD D).length) (fun D => (interL D C.at_.A).length + (interL (HD D) TW).length) hsplit_D
    rw [sum_map_add] at this; omega
  have hWA_minus_TW : (interL W C.at_.A).length = W.length - C.k + TW.length := by
    have hW_sub_AT : ∀ z ∈ W, z ∈ C.at_.A ++ C.at_.T := fun z hz => by
      obtain ⟨h1 | h2, _, _⟩ := (mem_pairW_iff C.G u v z).mp hz
      · rcases C.at_.hcov z with hA | hB | hT; exact List.mem_append.mpr (.inl hA); exact False.elim (C.at_.hAB_noE u me.huA z hB h1); exact List.mem_append.mpr (.inr hT)
      · rcases C.at_.hcov z with hA | hB | hT; exact List.mem_append.mpr (.inl hA); exact False.elim (C.at_.hAB_noE v me.hvA z hB h2); exact List.mem_append.mpr (.inr hT)
    have hW_split : (interL W C.at_.A).length + (interL W C.at_.T).length = W.length := by
      have hnd := List.nodup_append.mpr ⟨interL_nodup W C.at_.A, interL_nodup W C.at_.T, fun z hz w hw e => by
        subst e; exact C.at_.hAT_disj z ((mem_interL_iff W C.at_.A z).mp hz).2 ((mem_interL_iff W C.at_.T z).mp hw).2⟩
      have heq := nodup_len_eq_of_iff (pairW_nodup C.G u v) hnd (fun z => by
        simp only [List.mem_append, mem_interL_iff]; constructor
        · intro hz; rcases List.mem_append.mp (hW_sub_AT z hz) with h | h; exact .inl ⟨hz, h⟩; exact .inr ⟨hz, h⟩
        · rintro (h | h); exact h.1; exact h.1)
      rw [List.length_append] at heq; exact heq.symm
    have hT_split : TW.length + (interL W C.at_.T).length = C.k := by
      have h1 := diff_add_inter_nodup (A := C.at_.T) (B := W) C.at_.hTcut.1
      have h2 := nodup_len_eq_of_iff (interL_nodup C.at_.T W) (interL_nodup W C.at_.T) (fun z => by simp [mem_interL_iff, And.comm])
      rw [C.at_.hTlen] at h1; dsimp [TW]; omega
    omega
  have hsum_XD_le_HD_r : (wt.Ds.map (fun D => (XD D).length)).sum ≤
      (wt.Ds.map (fun D => (HD D).length)).sum + (wt.Ds.map rD).sum := by
    rw [← sum_map_add]; exact sum_map_le _ _ hlem_hi
  have hsumD_ge : 2 * c - 2 ≤ (wt.Ds.map (fun D => (interL D C.at_.A).length)).sum := by
    change Q.length + (wt.Ds.map rD).sum ≤ R at hR_bound
    have := C.hk4; have := me.hc_le_p; dsimp [R] at hR_bound; omega
  -- Exact unique D ∈ wt.Ds meeting A
  have hex_D : ∃ D ∈ wt.Ds, 0 < (interL D C.at_.A).length := Classical.byContradiction (fun hno => by
    have h0 : (wt.Ds.map (fun D => (interL D C.at_.A).length)).sum = 0 := by
      have hz : (wt.Ds.map (fun D => (interL D C.at_.A).length)).sum ≤ (wt.Ds.map (fun _ => 0)).sum :=
        sum_map_le _ _ (fun D hD => Classical.byContradiction (fun hpos => hno ⟨D, hD, by omega⟩))
      rw [sum_map_const, Nat.zero_mul] at hz; omega
    omega)
  obtain ⟨Di, hDi, hDi_pos⟩ := hex_D
  have hsumD_eq_Di : (wt.Ds.map (fun D => (interL D C.at_.A).length)).sum = (interL Di C.at_.A).length := by
    have hsplit := sum_map_filter_split (xs := wt.Ds) (fun D => decide (D = Di)) (fun D => (interL D C.at_.A).length)
    have hother0 : ((wt.Ds.filter (fun D => !decide (D = Di))).map (fun D => (interL D C.at_.A).length)).sum = 0 := by
      have hz : ((wt.Ds.filter (fun D => !decide (D = Di))).map (fun D => (interL D C.at_.A).length)).sum ≤ ((wt.Ds.filter (fun D => !decide (D = Di))).map (fun _ => 0)).sum :=
        sum_map_le _ _ (fun D hD => Classical.byContradiction (fun hp => ?_))
      rw [sum_map_const, Nat.zero_mul] at hz; omega
      have hne : D ≠ Di := by intro e; have := (List.mem_filter.mp hD).2; simp [e] at this
      exact hne (huniq_D D (List.mem_filter.mp hD).1 Di hDi (by omega) hDi_pos)
    have hDs_nd : wt.Ds.Nodup := wt.hDs_pw.imp_of_mem (fun {A B} hA _ hd e => by
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil A (wt.hDs_ne A hA); exact hd w hw (e.symm ▸ hw))
    have hfl : wt.Ds.filter (fun D => decide (D = Di)) = [Di] := by
      have hlen : (wt.Ds.filter (fun D => decide (D = Di))).length = 1 :=
        nodup_len_eq_of_iff (hDs_nd.filter _) (by simp : ([Di] : List (List (Fin n))).Nodup)
          (fun D => by simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hDi, h⟩⟩)
      cases hf : wt.Ds.filter (fun D => decide (D = Di)) with
      | nil => rw [hf] at hlen; simp at hlen
      | cons a r =>
        cases r with
        | nil =>
          have hmem_a : a ∈ wt.Ds.filter (fun D => decide (D = Di)) := by rw [hf]; simp
          have : a = Di := decide_eq_true_eq.mp (List.mem_filter.mp hmem_a).2
          rw [this]
        | cons _ _ => rw [hf] at hlen; simp at hlen
    rw [hfl, hother0] at hsplit; simpa using hsplit
  have hineq : (2 * c - 2) * L ≤ c * (C.k - 1) := by
    have h1 := Nat.mul_le_mul_right L (hsumD_eq_Di ▸ hsumD_ge)
    have h2 := hdouble Di hDi
    have h3 := Nat.mul_le_mul_left c (hXD_le_k1 Di hDi)
    omega
  -- Exact algebraic identity in Nat forces p0 = 2 and c = 2
  have hpc_eq2 : C.p0 = 2 ∧ c = 2 := by
    let b := c - 2
    let d := C.p0 - c
    let e := C.k - (2 * C.p0 + 1)
    have hc_eq : c = b + 2 := by omega
    have hp_eq : C.p0 = b + d + 2 := by have := me.hc_le_p; omega
    have hk_eq : C.k = 2 * b + 2 * d + e + 5 := by rcases C.hk_par with h | h <;> omega
    have hL_nat : L = b + 3 * d + e + 4 := by have := me.hc_le_p; dsimp [L, Ctx.n0]; omega
    have hc1_eq : 2 * c - 2 = 2 * b + 2 := by omega
    have hk1_eq : C.k - 1 = 2 * b + 2 * d + e + 4 := by have := C.hk4; omega
    have hident : (2 * b + 2) * (b + 3 * d + e + 4) =
        (b + 2) * (2 * b + 2 * d + e + 4) + (4 * b * d + b * e + 2 * b + 2 * d) := by
      have e1 : 2 * b * (3 * d) = 6 * (b * d) := by rw [Nat.mul_assoc, Nat.mul_left_comm b 3 d, ← Nat.mul_assoc]
      have e2 : 2 * b * b = 2 * (b * b) := Nat.mul_assoc 2 b b
      have e3 : 2 * b * e = 2 * (b * e) := Nat.mul_assoc 2 b e
      have e4 : b * (2 * b) = 2 * (b * b) := Nat.mul_left_comm b 2 b
      have e5 : b * (2 * d) = 2 * (b * d) := Nat.mul_left_comm b 2 d
      have e6 : 4 * b * d = 4 * (b * d) := Nat.mul_assoc 4 b d
      have e7 : 2 * (3 * d) = 6 * d := by omega
      have e8 : 2 * (2 * b) = 4 * b := by omega
      have e9 : 2 * (2 * d) = 4 * d := by omega
      have e10 : 2 * b * 4 = 8 * b := by rw [Nat.mul_comm (2 * b) 4, ← Nat.mul_assoc]
      have e11 : 2 * 4 = 8 := rfl
      simp only [Nat.add_mul, Nat.mul_add, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
      omega
    rw [hc1_eq, hL_nat, hc_eq, hk1_eq] at hineq
    have hb0 : b = 0 := by omega
    have hd0 : d = 0 := by omega
    exact ⟨by omega, by omega⟩
  obtain ⟨hp_eq2, hc_eq2⟩ := hpc_eq2
  -- Final configuration: p0 = 2, c = 2, R = 1, L = k - 1 = |XD Di|, |Di ∩ A| = 2, k >= 5
  have hk_ge5 : 5 ≤ C.k := by rcases C.hk_par with h | h <;> omega
  have hL_eq : L = C.k - 1 := by dsimp [L, Ctx.n0]; omega
  have hR_eq : R = 1 := by dsimp [R]; omega
  have hDiA_ge2 : 2 ≤ (interL Di C.at_.A).length := by have := hsumD_eq_Di ▸ hsumD_ge; omega
  have hDiA_eq2 : (interL Di C.at_.A).length = 2 := by
    have h1 := hdouble Di hDi; have h2 := hXD_le_k1 Di hDi; rw [hL_eq, hc_eq2] at h1
    have h1' : (interL Di C.at_.A).length * (C.k - 1) ≤ 2 * (C.k - 1) :=
      Nat.le_trans h1 (Nat.mul_le_mul_left 2 h2)
    have hle2 := Nat.le_of_mul_le_mul_right h1' (by omega : 0 < C.k - 1)
    omega
  have hXD_eq : (XD Di).length = C.k - 1 := by
    have h1 := hdouble Di hDi; have h2 := hXD_le_k1 Di hDi; rw [hL_eq, hc_eq2, hDiA_eq2] at h1; omega
  -- Every z ∈ Di ∩ A sees all of XD Di
  have hz_all_XD : ∀ z ∈ interL Di C.at_.A, ∀ x ∈ XD Di, C.G x z := fun z hz x hx => by
    have h1 := hny_XD Di hDi z hz
    have hiff := nodup_sub_eq_iff (((interL_nodup W C.at_.A).filter _).filter (fun w => adjB C.G w z)) ((interL_nodup W C.at_.A).filter _)
      (fun w hw => (List.mem_filter.mp hw).1)
      (Nat.le_antisymm (nodup_len_le_of_subset (((interL_nodup W C.at_.A).filter _).filter (fun w => adjB C.G w z)) (fun w hw => (List.mem_filter.mp hw).1))
        (by dsimp [XD] at hXD_eq ⊢; rw [hXD_eq, ← hL_eq]; exact h1))
    exact (adjB_iff C.G x z).mp (List.mem_filter.mp ((hiff x).mpr hx)).2
  -- Every x ∈ XD Di has NO neighbors outside P ∪ (Di ∩ A)
  have hx_only_P_DiA : ∀ x ∈ XD Di, ∀ w, C.G x w → w ∈ P ∨ w ∈ interL Di C.at_.A := fun x hx w hxw => by
    apply Classical.byContradiction; intro hnot
    have hwnP : w ∉ P := fun h => hnot (.inl h)
    have hwnD : w ∉ interL Di C.at_.A := fun h => hnot (.inr h)
    have hsub : ∀ q ∈ w :: interL Di C.at_.A, q ∈ diffL (cNbrs C.G x) P := fun q hq => by
      rcases List.mem_cons.mp hq with hqw | hqD
      · rw [hqw]; exact (mem_diffL_iff _ _ w).mpr ⟨(mem_cNbrs_iff C.G x w).mpr (.inr hxw), hwnP⟩
      · exact (mem_diffL_iff _ _ q).mpr ⟨(mem_cNbrs_iff C.G x q).mpr (.inr (hz_all_XD q hqD x hx)), fun hp => by
          rcases (hP_iff q).mp hp with hw' | rfl | rfl
          · exact wt.hDs_S Di hDi q ((mem_interL_iff Di C.at_.A q).mp hqD).1 (hW_sub_S q hw')
          · exact wt.hDs_U Di hDi u ((mem_interL_iff Di C.at_.A u).mp hqD).1 wt.huU
          · exact wt.hDs_V Di hDi v ((mem_interL_iff Di C.at_.A v).mp hqD).1 wt.hvV⟩
    have hle := nodup_len_le_of_subset (List.nodup_cons.mpr ⟨hwnD, interL_nodup Di C.at_.A⟩) hsub
    have := hallow x (List.mem_filter.mp hx).1; simp [hDiA_eq2] at hle; omega
  -- Since |XD Di| = k - 1 >= 4 > 0, Di contains an unmarked vertex of A in its boundary, so rD Di = 1, Q = [], rD Dj = 0 for Dj != Di
  have hrDi_ge1 : 1 ≤ rD Di := by
    obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil (XD Di) (fun h => by rw [h] at hXD_eq; simp at hXD_eq; omega)
    apply Classical.byContradiction; intro h0
    have hlen : (bdy C.G Di).length = C.k := by have := hD_bdy_ge Di hDi; dsimp [rD] at h0; omega
    have hcut : IsCut C.G (bdy C.G Di) := ⟨bdy_nodup C.G Di,
      atLeast_le_comps_exact C.hs (complL_nodup _) (adjB_iff C.G) (fun w => (mem_complL_iff _ w).symm)
        (atLeast_two_of_sep C.hs (wt.hDs_ne Di hDi) (fun h => wt.hDs_U Di hDi u h wt.huU)
          (fun h => wt.hU_S u wt.huU (wt.hbdyD Di hDi u h))
          (fun a ha h => ((mem_bdy_iff C.G Di a).mp h).1 ha) (fun _ h => h))⟩
    exact A_unmarked C x0 ((mem_interL_iff W C.at_.A x0).mp (List.mem_filter.mp hx0).1).2
      ⟨bdy C.G Di, hcut, hlen, hXD_sub_bdy Di hDi x0 hx0⟩
  have hQ_eq0 : Q.length = 0 := by
    have haux : ∀ (xs : List (List (Fin n))), Di ∈ xs → rD Di ≤ (xs.map rD).sum := fun xs hm => by
      induction xs with | nil => cases hm | cons a r ih => rcases List.mem_cons.mp hm with h1 | hr; rw [h1]; simp; simp only [List.map_cons, List.sum_cons]; have := ih hr; omega
    have h1 := haux wt.Ds hDi; change Q.length + (wt.Ds.map rD).sum ≤ R at hR_bound; omega
  have hr_other0 : ∀ Dj ∈ wt.Ds, Dj ≠ Di → rD Dj = 0 := fun Dj hDj hne => by
    have haux : ∀ (xs : List (List (Fin n))), xs.Nodup → Di ∈ xs → Dj ∈ xs → Di ≠ Dj →
        rD Di + rD Dj ≤ (xs.map rD).sum := by
      intro xs hnd h1 h2 hne'
      induction xs with
      | nil => cases h1
      | cons a r ih =>
        rw [List.nodup_cons] at hnd
        rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with rfl | h2r
        · exact False.elim (hne' rfl)
        · have hle_sum : ∀ xs : List (List (Fin n)), Dj ∈ xs → rD Dj ≤ (xs.map rD).sum := fun xs hm => by
            induction xs with | nil => cases hm | cons b rb ihr => rcases List.mem_cons.mp hm with h' | h'; rw [h']; simp; simp only [List.map_cons, List.sum_cons]; have := ihr h'; omega
          have := hle_sum r h2r
          simp only [List.map_cons, List.sum_cons]; omega
        · have hle_sum : ∀ xs : List (List (Fin n)), Di ∈ xs → rD Di ≤ (xs.map rD).sum := fun xs hm => by
            induction xs with | nil => cases hm | cons b rb ihr => rcases List.mem_cons.mp hm with h' | h'; rw [h']; simp; simp only [List.map_cons, List.sum_cons]; have := ihr h'; omega
          have := hle_sum r h1r
          simp only [List.map_cons, List.sum_cons]; omega
        · have := ih hnd.2 h1r h2r; simp only [List.map_cons, List.sum_cons]; omega
    have hDs_nd : wt.Ds.Nodup := wt.hDs_pw.imp_of_mem (fun {A B} hA _ hd e => by
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil A (wt.hDs_ne A hA); exact hd w hw (e.symm ▸ hw))
    have h1 := haux wt.Ds hDs_nd hDi hDj hne.symm; change Q.length + (wt.Ds.map rD).sum ≤ R at hR_bound; omega
  -- Hence W ∩ A = XD Di
  have hWA_eq_XD : ∀ w ∈ interL W C.at_.A, w ∈ XD Di := fun w hw => by
    have hnwQ : w ∉ Q := fun h => by have := List.length_pos_of_mem h; omega
    have hex : ∃ D ∈ wt.Ds, D.any (fun r => adjB C.G w r) = true := Classical.byContradiction (fun hno =>
      hnwQ (List.mem_filter.mpr ⟨((mem_interL_iff W C.at_.A w).mp hw).1, List.all_eq_true.mpr (fun D hD => by
        cases ha' : D.any (fun r => adjB C.G w r); rfl; exact False.elim (hno ⟨D, hD, ha'⟩))⟩))
    obtain ⟨Dj, hDj, hhit⟩ := hex
    by_cases heq : Dj = Di
    · exact List.mem_filter.mpr ⟨hw, heq ▸ hhit⟩
    · exfalso
      have hr0 := hr_other0 Dj hDj heq
      have hlen : (bdy C.G Dj).length = C.k := by have := hD_bdy_ge Dj hDj; dsimp [rD] at hr0; omega
      have hcut : IsCut C.G (bdy C.G Dj) := ⟨bdy_nodup C.G Dj,
        atLeast_le_comps_exact C.hs (complL_nodup _) (adjB_iff C.G) (fun q => (mem_complL_iff _ q).symm)
          (atLeast_two_of_sep C.hs (wt.hDs_ne Dj hDj) (fun h => wt.hDs_U Dj hDj u h wt.huU)
            (fun h => wt.hU_S u wt.huU (wt.hbdyD Dj hDj u h))
            (fun a ha h => ((mem_bdy_iff C.G Dj a).mp h).1 ha) (fun _ h => h))⟩
      rcases List.any_eq_true.mp hhit with ⟨r, hrD, hwr⟩
      have hwb : w ∈ bdy C.G Dj := (mem_bdy_iff C.G Dj w).mpr
        ⟨fun h => wt.hDs_S Dj hDj w h (hW_sub_S w ((mem_interL_iff W C.at_.A w).mp hw).1), r, hrD, C.hs.2 _ _ ((adjB_iff C.G w r).mp hwr)⟩
      exact A_unmarked C w ((mem_interL_iff W C.at_.A w).mp hw).2 ⟨bdy C.G Dj, hcut, hlen, hwb⟩
  -- Pick z ∈ Di ∩ A and bound |cNbrs z| <= |XD Di| + 2 = k + 1 < k + 3 = n0
  obtain ⟨z, hzDiA⟩ := List.exists_mem_of_ne_nil (interL Di C.at_.A) (fun h => by rw [h] at hDiA_eq2; simp at hDiA_eq2)
  obtain ⟨hzD, hzA⟩ := (mem_interL_iff Di C.at_.A z).mp hzDiA
  have hcz_sub : ∀ w ∈ cNbrs C.G z, w ∈ XD Di ++ interL Di C.at_.A := fun w hw => by
    rcases (mem_cNbrs_iff C.G z w).mp hw with rfl | hzw
    · exact List.mem_append.mpr (.inr hzDiA)
    · rcases C.at_.hcov w with hwA | hwB | hwT
      · by_cases hwP : w ∈ P
        · rcases (hP_iff w).mp hwP with hwW | hwu | hwv
          · exact List.mem_append.mpr (.inl (hWA_eq_XD w ((mem_interL_iff W C.at_.A w).mpr ⟨hwW, hwA⟩)))
          · exact False.elim (wt.hDs_noE_U Di hDi z hzD u wt.huU (hwu ▸ hzw))
          · exact False.elim (wt.hDs_noE_V Di hDi z hzD v wt.hvV (hwv ▸ hzw))
        · -- w ∈ A \ P: shares >= L = k - 1 common neighbors with u in XD Di, so sees some x ∈ XD Di, hence w ∈ Di ∩ A!
          have hnu : ¬ C.G u w := fun h => hwP ((mem_unionL_iff _ _ w).mpr (.inl ((mem_cNbrs_iff C.G u w).mpr (.inr h))))
          have hne_uw : u ≠ w := fun e => hwP (e ▸ (mem_unionL_iff _ _ u).mpr (.inl ((mem_cNbrs_iff C.G u u).mpr (.inl rfl))))
          obtain ⟨hinter, hmemA⟩ := me.hL_inter u me.huA w hwA hne_uw hnu
          obtain ⟨x, hxm⟩ := List.exists_mem_of_ne_nil (interL (cNbrs C.G u) (cNbrs C.G w)) (fun h => by rw [h] at hinter; simp at hinter; dsimp [Ctx.n0] at hinter; omega)
          obtain ⟨hxA, hxu, hxw⟩ := hmemA x hxm
          obtain ⟨h1, h2⟩ := (mem_interL_iff _ _ x).mp hxm
          have hux : C.G u x := ((mem_cNbrs_iff C.G u x).mp h1).resolve_left hxu
          have hwx : C.G w x := ((mem_cNbrs_iff C.G w x).mp h2).resolve_left hxw
          have hxv : x ≠ v := fun e => hwP ((mem_unionL_iff _ _ w).mpr (.inr ((mem_cNbrs_iff C.G v w).mpr (.inr (C.hs.2 _ _ (e ▸ hwx))))))
          have hxX := hWA_eq_XD x ((mem_interL_iff W C.at_.A x).mpr ⟨(mem_pairW_iff C.G u v x).mpr ⟨.inl hux, hxu, hxv⟩, hxA⟩)
          exact List.mem_append.mpr (.inr ((hx_only_P_DiA x hxX w (C.hs.2 _ _ hwx)).resolve_left hwP))
      · exact False.elim (C.at_.hAB_noE z hzA w hwB hzw)
      · -- w ∈ T: cannot be in W (clique N_A(w)), cannot be in T \ W (else XD Di ⊆ N[z] \ N[w], size k-1 >= 4 > 2 = p0)
        exfalso
        by_cases hwW : w ∈ W
        · obtain ⟨huv_w, _, _⟩ := (mem_pairW_iff C.G u v w).mp hwW
          rcases huv_w with huw | hvw
          · have hzu := C.T_clique hwT z ((mem_nbrsIn_iff C.G w C.at_.A z).mpr ⟨hzA, C.hs.2 _ _ hzw⟩)
              u ((mem_nbrsIn_iff C.G w C.at_.A u).mpr ⟨me.huA, C.hs.2 _ _ huw⟩) (fun e => wt.hDs_U Di hDi u (e ▸ hzD) wt.huU)
            exact wt.hDs_noE_U Di hDi z hzD u wt.huU hzu
          · have hzv := C.T_clique hwT z ((mem_nbrsIn_iff C.G w C.at_.A z).mpr ⟨hzA, C.hs.2 _ _ hzw⟩)
              v ((mem_nbrsIn_iff C.G w C.at_.A v).mpr ⟨me.hvA, C.hs.2 _ _ hvw⟩) (fun e => wt.hDs_V Di hDi v (e ▸ hzD) wt.hvV)
            exact wt.hDs_noE_V Di hDi z hzD v wt.hvV hzv
        · have hw_nP : w ∉ P := fun h => by
            rcases (hP_iff w).mp h with h1 | rfl | rfl
            · exact hwW h1
            · exact C.at_.hAT_disj u me.huA hwT
            · exact C.at_.hAT_disj v me.hvA hwT
          have hsub : ∀ x ∈ XD Di, x ∈ diffL (cNbrs C.G z) (cNbrs C.G w) := fun x hx => by
            have hxA := ((mem_interL_iff W C.at_.A x).mp (List.mem_filter.mp hx).1).2
            have hxz : C.G x z := hz_all_XD z hzDiA x hx
            have hxw : ¬ C.G x w := fun h => (hx_only_P_DiA x hx w h).elim hw_nP (fun h' => C.at_.hAT_disj w ((mem_interL_iff Di C.at_.A w).mp h').2 hwT)
            exact (mem_diffL_iff _ _ x).mpr ⟨(mem_cNbrs_iff C.G z x).mpr (.inr (C.hs.2 _ _ hxz)), fun h => hxw (C.hs.2 _ _ (((mem_cNbrs_iff C.G w x).mp h).resolve_left (fun e => C.at_.hAT_disj x hxA (e ▸ hwT))))⟩
          have hle := nodup_len_le_of_subset ((interL_nodup W C.at_.A).filter _) hsub
          have hd := C.diff_le_of_union (m := C.p0) (by
            have heq := nodup_len_eq_of_iff (unionL_nodup (cNbrs C.G z) (cNbrs C.G w)) (unionL_nodup (cNbrs C.G w) (cNbrs C.G z)) (fun q => by simp [mem_unionL_iff, Or.comm])
            exact edge4_union C hzA hzw)
          dsimp [XD] at hXD_eq
          omega
  have hle := nodup_len_le_of_subset (cNbrs_nodup C.G z) hcz_sub
  rw [List.length_append, hXD_eq, hDiA_eq2] at hle
  have hcz := C.cNbrs_ge z; dsimp [Ctx.n0] at hcz; omega

end UpperBoundSection

/-- Main theorem (Theorem 1.1 upper and lower bounds): for every finite simple
    connected noncomplete claw-free minimally `t`-tough graph with `t = p/q >= 2`,
    `t` is a half-integer `k/2` with `k >= 4`, and `2t <= minDeg G <= ceil(3t) - 2`. -/
theorem clawfree_min_tough_degree_bounds {n : Nat} (G : Rel n)
    (hs : Simple G) (_hconn : Connected G) (hcf : IsClawFree G)
    {p q : Nat} (hq : 0 < q) (hge2 : 2 * q ≤ p) (hmt : MinimallyTough G p q) :
    (∃ k : Nat, 4 ≤ k ∧ k * q = 2 * p) ∧
    2 * p ≤ q * minDeg G ∧
    minDeg G ≤ (3 * p + q - 1) / q - 2 := by
  obtain ⟨hnc, ht, hat, hcrit⟩ := hmt
  obtain ⟨k, T, hTcut, hTlen, hmin⟩ := exists_min_cut hs hnc
  obtain ⟨hk4, hk_eq⟩ := min_cut_eq_2t hs hnc hcf hq hge2 ht hat ⟨T, hTcut, hTlen⟩ hmin
  have hlo_k : k ≤ minDeg G := minDeg_ge_k hs ⟨T, hTcut, hTlen⟩ hmin
  have hlo : 2 * p ≤ q * minDeg G := by
    calc 2 * p = k * q := hk_eq.symm
      _ = q * k := Nat.mul_comm k q
      _ ≤ q * minDeg G := Nat.mul_le_mul_left q hlo_k
  have hhi_eq := ceil3t_eq hq hge2 hk_eq
  have hhi : minDeg G ≤ (3 * p + q - 1) / q - 2 := by
    rw [hhi_eq]
    apply Classical.byContradiction; intro hgt
    let p0 := (k - 1) / 2
    have hδ : k + p0 ≤ minDeg G := by omega
    have hk_par : k = 2 * p0 + 1 ∨ k = 2 * p0 + 2 := by omega
    have hp_odd : k = 2 * p0 + 1 → 2 ≤ p0 := by omega
    have hp1 : 1 ≤ p0 := by omega
    have ht2 : Tough G k 2 := (tough_k2_of_pq hq hk_eq).mp ht
    have hcrit2 : ∀ u v : Fin n, G u v → ¬ Tough (deleteEdge G u v) k 2 := fun u v huv h =>
      hcrit u v huv ((tough_k2_of_pq hq hk_eq).mpr h)
    obtain ⟨at_⟩ := exists_atom hs hcf (by omega) ⟨T, hTcut, hTlen⟩ hmin
    let C : Ctx n := { G := G, hs := hs, hcf := hcf, k := k, p0 := p0, hk4 := hk4, hp1 := hp1,
                       hk_par := hk_par, hp_odd := hp_odd, ht := ht2, hcrit := hcrit2,
                       hmin := hmin, hδ := hδ, at_ := at_ }
    obtain ⟨me⟩ := exists_max_edge C
    by_cases hc1 : me.c = 1
    · exact case_c_eq_1 C me hc1
    · exact case_c_ge_2 C me (by have := me.hc_ge1; omega)
  exact ⟨⟨k, hk4, hk_eq⟩, hlo, hhi⟩

/-- Corollary 1.2: every finite simple connected noncomplete claw-free
    minimally `2`-tough graph has minimum degree exactly `4`. -/
theorem clawfree_min_tough_two_exact {n : Nat} (G : Rel n)
    (hs : Simple G) (hconn : Connected G) (hcf : IsClawFree G)
    (hmt : MinimallyTough G 2 1) : minDeg G = 4 := by
  obtain ⟨_, hlo, hhi⟩ := clawfree_min_tough_degree_bounds G hs hconn hcf (by omega) (by omega) hmt
  omega

/-- Specialization at `t = 8`: minimum degree is at most `22`. -/
theorem clawfree_min_tough_eight_le_22 {n : Nat} (G : Rel n)
    (hs : Simple G) (hconn : Connected G) (hcf : IsClawFree G)
    (hmt : MinimallyTough G 8 1) : minDeg G ≤ 22 := by
  obtain ⟨_, _, hhi⟩ := clawfree_min_tough_degree_bounds G hs hconn hcf (by omega) (by omega) hmt
  omega

end ClawFree