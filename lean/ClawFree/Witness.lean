module
public import ClawFree.Atom

/-! Edge-deletion witness extraction and Lemma 3.1 (classification of
    non-pair witnesses and pair witnesses) for minimally `(k/2)`-tough
    claw-free graphs with `minDeg >= k + p0`. -/
@[expose] public section
namespace ClawFree

noncomputable section WitnessSection
variable {n : Nat}

/-- An edge-deletion witness for edge `u v` in `G` under `Tough G k 2`. -/
structure EdgeWitness (G : Rel n) (k p0 : Nat) (u v : Fin n) where
  S : List (Fin n)
  U : List (Fin n)
  V : List (Fin n)
  Ds : List (List (Fin n))
  hSn : S.Nodup
  huU : u ∈ U
  hvV : v ∈ V
  hUn : U.Nodup
  hVn : V.Nodup
  hU_S : ∀ x ∈ U, x ∉ S
  hV_S : ∀ x ∈ V, x ∉ S
  hUV_disj : ∀ x ∈ U, x ∉ V
  hUV_only_e : ∀ x ∈ U, ∀ y ∈ V, G x y → (x = u ∧ y = v)
  hDs_ne : ∀ D ∈ Ds, D ≠ []
  hDs_n : ∀ D ∈ Ds, D.Nodup
  hDs_S : ∀ D ∈ Ds, ∀ x ∈ D, x ∉ S
  hDs_U : ∀ D ∈ Ds, ∀ x ∈ D, x ∉ U
  hDs_V : ∀ D ∈ Ds, ∀ x ∈ D, x ∉ V
  hDs_pw : Ds.Pairwise (fun D₁ D₂ => ∀ x ∈ D₁, x ∉ D₂)
  hDs_noE_D : Ds.Pairwise (fun D₁ D₂ => ∀ x ∈ D₁, ∀ y ∈ D₂, ¬ G x y)
  hDs_noE_U : ∀ D ∈ Ds, ∀ x ∈ D, ∀ y ∈ U, ¬ G x y
  hDs_noE_V : ∀ D ∈ Ds, ∀ x ∈ D, ∀ y ∈ V, ¬ G x y
  hcov : ∀ x : Fin n, x ∈ S ∨ x ∈ U ∨ x ∈ V ∨ ∃ D ∈ Ds, x ∈ D
  hbdyU : ∀ w ∈ bdy G U, w = v ∨ w ∈ S
  hbdyV : ∀ w ∈ bdy G V, w = u ∨ w ∈ S
  hbdyD : ∀ D ∈ Ds, ∀ w ∈ bdy G D, w ∈ S
  hS_lt : 2 * S.length < k * (Ds.length + 2)
  hS_le : 2 * S.length ≤ k * Ds.length + k + 2 * p0

theorem exists_edge_witness {G : Rel n} (hs : Simple G) {k p0 : Nat}
    (hk_par : k = 2 * p0 + 1 ∨ k = 2 * p0 + 2)
    (ht : Tough G k 2) {u v : Fin n} (huv : G u v)
    (hcrit : ¬ Tough (deleteEdge G u v) k 2) :
    Nonempty (EdgeWitness G k p0 u v) := by
  have hex : ∃ (S : List (Fin n)) (c : Nat),
      S.Nodup ∧ 2 ≤ c ∧ AtLeast (deleteEdge G u v) S c ∧ 2 * S.length < k * c :=
    Classical.byContradiction (fun hno => hcrit (fun S hSn c hc2 ha =>
      Classical.byContradiction (fun hlt => hno ⟨S, c, hSn, hc2, ha, by omega⟩)))
  obtain ⟨S, c, hSn, hc2, ha, hlt⟩ := hex
  have hsd : Simple (deleteEdge G u v) :=
    ⟨fun w h => hs.1 w h.1, fun x y h => ⟨hs.2 x y h.1, fun d => h.2 (d.elim (fun z => .inr ⟨z.2, z.1⟩) (fun z => .inl ⟨z.2, z.1⟩))⟩⟩
  let cs := comps (deleteEdge G u v) S
  have hc_le : c ≤ cs.length := atLeast_le_comps_exact hsd (complL_nodup S) (adjB_iff _)
    (fun w => (mem_complL_iff S w).symm) ha
  have hlt_cs : 2 * S.length < k * cs.length := Nat.lt_of_lt_of_le hlt (Nat.mul_le_mul_left k hc_le)
  obtain ⟨hne, hnd, hsub, hcon, hclo, hcov, hpw, _⟩ := allComps_spec hsd (complL_nodup S) (adjB_iff _)
  -- u, v ∉ S (else G - S = (G - uv) - S)
  have hnotS_uv : u ∉ S ∧ v ∉ S := by
    constructor
    · intro huS
      have haG : AtLeast G S cs.length := by
        obtain ⟨r, hr, hsep⟩ := atLeast_of_comps hsd (complL_nodup S) (adjB_iff _) (fun w => (mem_complL_iff S w).symm)
        refine ⟨r, hr, fun i j hij hrr => hsep i j hij ?_⟩
        have hback : ∀ {a b : Fin n}, Reach G S a b → Reach (deleteEdge G u v) S a b := by
          intro a b hrG; induction hrG with
          | refl h => exact .refl h
          | @step w z _ he hz ih =>
            refine .step ih ⟨he, fun d => ?_⟩ hz
            rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (‹Reach G S a w›).live.2 huS
            · exact hz huS
        exact hback hrr
      have hbd := ht S hSn cs.length (by omega) haG; omega
    · intro hvS
      have haG : AtLeast G S cs.length := by
        obtain ⟨r, hr, hsep⟩ := atLeast_of_comps hsd (complL_nodup S) (adjB_iff _) (fun w => (mem_complL_iff S w).symm)
        refine ⟨r, hr, fun i j hij hrr => hsep i j hij ?_⟩
        have hback : ∀ {a b : Fin n}, Reach G S a b → Reach (deleteEdge G u v) S a b := by
          intro a b hrG; induction hrG with
          | refl h => exact .refl h
          | @step w z _ he hz ih =>
            refine .step ih ⟨he, fun d => ?_⟩ hz
            rcases d with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz hvS
            · exact (‹Reach G S a w›).live.2 hvS
        exact hback hrr
      have hbd := ht S hSn cs.length (by omega) haG; omega
  obtain ⟨huS, hvS⟩ := hnotS_uv
  obtain ⟨U, hUm, huU⟩ := hcov u ((mem_complL_iff S u).mpr huS)
  obtain ⟨V, hVm, hvV⟩ := hcov v ((mem_complL_iff S v).mpr hvS)
  -- U ≠ V (else edge uv is redundant for reachability in G - S)
  have hneUV : U ≠ V := fun heq => by
    subst heq
    have huv_r : Reach (deleteEdge G u v) S u v :=
      Reach.of_reachIn (fun w hw => (mem_complL_iff S w).mp hw) (hcon U hUm u huU v hvV)
    have haG : AtLeast G S cs.length := by
      obtain ⟨r, hr, hsep⟩ := atLeast_of_comps hsd (complL_nodup S) (adjB_iff _) (fun w => (mem_complL_iff S w).symm)
      refine ⟨r, hr, fun i j hij hrr => hsep i j hij ?_⟩
      have hback : ∀ {a b : Fin n}, Reach G S a b → Reach (deleteEdge G u v) S a b := by
        intro a b hrG; induction hrG with
        | refl h => exact .refl h
        | @step w z _ he hz ih =>
          by_cases hd : (w = u ∧ z = v) ∨ (w = v ∧ z = u)
          · rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ih.trans huv_r
            · exact ih.trans (huv_r.rev hsd)
          · exact .step ih ⟨he, hd⟩ hz
      exact hback hrr
    have hbd := ht S hSn cs.length (by omega) haG; omega
  let Ds := cs.filter (fun D => decide (D ≠ U ∧ D ≠ V))
  have hcs_nd : cs.Nodup := hpw.imp_of_mem (fun {A B} hA _ hd e => by
    subst e; obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil A (hne A hA); exact hd w hw hw)
  have hcs_len : cs.length = Ds.length + 2 := by
    have heq := nodup_len_eq_of_iff (hcs_nd.filter (fun D => decide (D ≠ U ∧ D ≠ V)))
      ((hcs_nd.erase U).erase V) (fun D => by
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hD, hnu, hnv⟩; exact (List.mem_erase_of_ne hnv).mpr ((List.mem_erase_of_ne hnu).mpr hD)
      · intro hD
        have hnv : D ≠ V := fun e => by subst e; exact List.Nodup.not_mem_erase (hcs_nd.erase U) hD
        have hD' := List.mem_of_mem_erase hD
        have hnu : D ≠ U := fun e => by subst e; exact List.Nodup.not_mem_erase hcs_nd hD'
        exact ⟨List.mem_of_mem_erase hD', hnu, hnv⟩)
    have hVm' : V ∈ cs.erase U := (List.mem_erase_of_ne hneUV.symm).mpr hVm
    have hler1 : (cs.erase U).length = cs.length - 1 := List.length_erase_of_mem hUm
    have hler2 : ((cs.erase U).erase V).length = (cs.erase U).length - 1 := List.length_erase_of_mem hVm'
    rw [hler2] at heq
    have h2 : 2 ≤ cs.length := by omega
    change cs.length = (cs.filter (fun D => decide (D ≠ U ∧ D ≠ V))).length + 2
    omega
  have hmem_D : ∀ D ∈ Ds, D ∈ cs ∧ D ≠ U ∧ D ≠ V := fun D hD => by
    have hm := List.mem_filter.mp hD
    exact ⟨hm.1, (decide_eq_true_eq.mp hm.2).1, (decide_eq_true_eq.mp hm.2).2⟩
  have hS_lt : 2 * S.length < k * (Ds.length + 2) := by rwa [← hcs_len]
  have hS_le : 2 * S.length ≤ k * Ds.length + k + 2 * p0 := by
    rcases hk_par with rfl | rfl
    · rw [Nat.mul_add] at hS_lt
      have : (2 * p0 + 1) * 2 = (2 * p0 + 1) + 2 * p0 + 1 := by omega
      omega
    · have h1 : (2 * p0 + 2) * (Ds.length + 2) = (2 * p0 + 2) * Ds.length + 4 * p0 + 4 := by
        rw [Nat.mul_add]; omega
      have h2 : 2 * S.length + 1 ≤ (2 * p0 + 2) * (Ds.length + 2) := hS_lt
      have heven : ((2 * p0 + 2) * Ds.length + 4 * p0 + 4) % 2 = 0 := by
        have : (2 * p0 + 2) * Ds.length = 2 * ((p0 + 1) * Ds.length) := by
          rw [show 2 * p0 + 2 = 2 * (p0 + 1) by omega, Nat.mul_assoc]
        omega
      omega
  have hUV_disj : ∀ x ∈ U, x ∉ V := fun x hx hy => hneUV (pairwise_eq_of_mem hpw hUm hVm hx hy)
  have hDs_pw : Ds.Pairwise (fun D₁ D₂ => ∀ x ∈ D₁, x ∉ D₂) := hpw.filter _
  have hUV_only_e : ∀ x ∈ U, ∀ y ∈ V, G x y → (x = u ∧ y = v) := fun x hx y hy hxy =>
    Classical.byContradiction (fun hnot => by
      have hnot' : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := fun d => by
        rcases d with h1 | ⟨h1, h2⟩
        · exact hnot h1
        · exact hUV_disj v (h1 ▸ hx) hvV
      exact hUV_disj y (hclo U hUm x hx y (hsub V hVm y hy) ⟨hxy, hnot'⟩) hy)
  have hnoE_del : ∀ C₁ C₂, C₁ ∈ cs → C₂ ∈ cs → C₁ ≠ C₂ →
      ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ deleteEdge G u v x y := fun C₁ C₂ h1 h2 hne' x hx y hy hxy =>
    hne' (pairwise_eq_of_mem hpw h1 h2 (hclo C₁ h1 x hx y (hsub C₂ h2 y hy) hxy) hy)
  have hnot_uv_in_D : ∀ D ∈ Ds, u ∉ D ∧ v ∉ D := fun D hD =>
    let ⟨hDm, hnu, hnv⟩ := hmem_D D hD
    ⟨fun h => hnu (pairwise_eq_of_mem hpw hDm hUm h huU),
     fun h => hnv (pairwise_eq_of_mem hpw hDm hVm h hvV)⟩
  have hnoE_D_other : ∀ D ∈ Ds, ∀ C ∈ cs, C ≠ D → ∀ x ∈ D, ∀ y ∈ C, ¬ G x y := by
    intro D hD C hC hne' x hx y hy hxy
    have ⟨hxu, hxv⟩ := hnot_uv_in_D D hD
    exact hnoE_del D C (hmem_D D hD).1 hC hne'.symm x hx y hy ⟨hxy, fun d => by
      rcases d with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact hxu hx; exact hxv hx⟩
  exact ⟨{
    S := S, U := U, V := V, Ds := Ds
    hSn := hSn, huU := huU, hvV := hvV, hUn := hnd U hUm, hVn := hnd V hVm
    hU_S := fun x hx => (mem_complL_iff S x).mp (hsub U hUm x hx)
    hV_S := fun x hx => (mem_complL_iff S x).mp (hsub V hVm x hx)
    hUV_disj := hUV_disj, hUV_only_e := hUV_only_e
    hDs_ne := fun D hD => hne D (hmem_D D hD).1
    hDs_n := fun D hD => hnd D (hmem_D D hD).1
    hDs_S := fun D hD x hx => (mem_complL_iff S x).mp (hsub D (hmem_D D hD).1 x hx)
    hDs_U := fun D hD x hx hu => (hmem_D D hD).2.1 (pairwise_eq_of_mem hpw (hmem_D D hD).1 hUm hx hu)
    hDs_V := fun D hD x hx hv => (hmem_D D hD).2.2 (pairwise_eq_of_mem hpw (hmem_D D hD).1 hVm hx hv)
    hDs_pw := hDs_pw
    hDs_noE_D := (hpw.filter _).imp_of_mem (fun {D₁ D₂} h1 h2 hd =>
      hnoE_D_other D₁ h1 D₂ (hmem_D D₂ h2).1 (fun e => by
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil D₁ (hne D₁ (hmem_D D₁ h1).1)
        exact hd w hw (e.symm ▸ hw)))
    hDs_noE_U := fun D hD => hnoE_D_other D hD U hUm (hmem_D D hD).2.1.symm
    hDs_noE_V := fun D hD => hnoE_D_other D hD V hVm (hmem_D D hD).2.2.symm
    hcov := fun x => by
      by_cases hxS : x ∈ S
      · exact .inl hxS
      · obtain ⟨C, hCm, hxC⟩ := hcov x ((mem_complL_iff S x).mpr hxS)
        by_cases hCU : C = U
        · exact .inr (.inl (hCU ▸ hxC))
        · by_cases hCV : C = V
          · exact .inr (.inr (.inl (hCV ▸ hxC)))
          · exact .inr (.inr (.inr ⟨C, List.mem_filter.mpr ⟨hCm, decide_eq_true ⟨hCU, hCV⟩⟩, hxC⟩))
    hbdyU := fun w hw => by
      obtain ⟨hwnU, y, hyU, hyw⟩ := (mem_bdy_iff G U w).mp hw
      by_cases hwS : w ∈ S
      · exact .inr hwS
      · obtain ⟨C, hCm, hwC⟩ := hcov w ((mem_complL_iff S w).mpr hwS)
        by_cases hCU : C = U
        · exact False.elim (hwnU (hCU ▸ hwC))
        · by_cases hCV : C = V
          · exact .inl (hUV_only_e y hyU w (hCV ▸ hwC) hyw).2
          · exact False.elim (hnoE_D_other C (List.mem_filter.mpr ⟨hCm, decide_eq_true ⟨hCU, hCV⟩⟩) U hUm (Ne.symm hCU) w hwC y hyU (hs.2 _ _ hyw))
    hbdyV := fun w hw => by
      obtain ⟨hwnV, y, hyV, hyw⟩ := (mem_bdy_iff G V w).mp hw
      by_cases hwS : w ∈ S
      · exact .inr hwS
      · obtain ⟨C, hCm, hwC⟩ := hcov w ((mem_complL_iff S w).mpr hwS)
        by_cases hCV : C = V
        · exact False.elim (hwnV (hCV ▸ hwC))
        · by_cases hCU : C = U
          · exact .inl (hUV_only_e w (hCU ▸ hwC) y hyV (hs.2 _ _ hyw)).1
          · exact False.elim (hnoE_D_other C (List.mem_filter.mpr ⟨hCm, decide_eq_true ⟨hCU, hCV⟩⟩) V hVm (Ne.symm hCV) w hwC y hyV (hs.2 _ _ hyw))
    hbdyD := fun D hD w hw => by
      obtain ⟨hwnD, y, hyD, hyw⟩ := (mem_bdy_iff G D w).mp hw
      apply Classical.byContradiction; intro hwS
      obtain ⟨C, hCm, hwC⟩ := hcov w ((mem_complL_iff S w).mpr hwS)
      by_cases hCD : C = D
      · exact hwnD (hCD ▸ hwC)
      · exact hnoE_D_other D hD C hCm hCD y hyD w hwC hyw
    hS_lt := hS_lt, hS_le := hS_le }⟩

/-- Lemma 3.1(i): if `max(|U|, |V|) >= 2`, then both `|U| >= 2` and `|V| >= 2`,
    at least one of `u, v` is marked, and every vertex of `S` is marked. -/
theorem witness_type_i {G : Rel n} (hs : Simple G) (hcf : IsClawFree G) {k p0 : Nat}
    (hk_par : k = 2 * p0 + 1 ∨ k = 2 * p0 + 2)
    (hp_odd : k = 2 * p0 + 1 → 2 ≤ p0) (hp1 : 1 ≤ p0)
    (hmin : ∀ W : List (Fin n), IsCut G W → k ≤ W.length)
    (hδ : k + p0 ≤ minDeg G) {u v : Fin n} (huv : G u v)
    (wt : EdgeWitness G k p0 u v) (hmax : 2 ≤ wt.U.length ∨ 2 ≤ wt.V.length) :
    2 ≤ wt.U.length ∧ 2 ≤ wt.V.length ∧
      (Marked G k u ∨ Marked G k v) ∧ ∀ s ∈ wt.S, Marked G k s := by
  let U' := if 2 ≤ wt.U.length then wt.U.erase u else wt.U
  let V' := if 2 ≤ wt.V.length then wt.V.erase v else wt.V
  have hU'ne : U' ≠ [] := by
    unfold U'; split
    · have hl := List.length_erase_of_mem wt.huU
      intro h; rw [h] at hl; simp at hl; omega
    · exact List.ne_nil_of_mem wt.huU
  have hV'ne : V' ≠ [] := by
    unfold V'; split
    · have hl := List.length_erase_of_mem wt.hvV
      intro h; rw [h] at hl; simp at hl; omega
    · exact List.ne_nil_of_mem wt.hvV
  have hU'sub : ∀ x ∈ U', x ∈ wt.U := fun x hx => by unfold U' at hx; split at hx; exact List.mem_of_mem_erase hx; exact hx
  have hV'sub : ∀ x ∈ V', x ∈ wt.V := fun x hx => by unfold V' at hx; split at hx; exact List.mem_of_mem_erase hx; exact hx
  let allSets := U' :: V' :: wt.Ds
  have hpw_disj : allSets.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, wt.hDs_pw⟩⟩
    · intro C hC x hxU' hxC
      rcases List.mem_cons.mp hC with rfl | hD
      · exact wt.hUV_disj x (hU'sub x hxU') (hV'sub x hxC)
      · exact wt.hDs_U C hD x hxC (hU'sub x hxU')
    · intro D hD x hxV' hxD; exact wt.hDs_V D hD x hxD (hV'sub x hxV')
  have hpw_noE : allSets.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ G x y) := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, wt.hDs_noE_D⟩⟩
    · intro C hC x hxU' y hyC hxy
      rcases List.mem_cons.mp hC with rfl | hD
      · obtain ⟨rfl, rfl⟩ := wt.hUV_only_e x (hU'sub x hxU') y (hV'sub y hyC) hxy
        rcases hmax with h2U | h2V
        · unfold U' at hxU'; rw [ite_eq_left h2U] at hxU'; exact List.Nodup.not_mem_erase wt.hUn hxU'
        · unfold V' at hyC; rw [ite_eq_left h2V] at hyC; exact List.Nodup.not_mem_erase wt.hVn hyC
      · exact wt.hDs_noE_U C hD y hyC x (hU'sub x hxU') (hs.2 _ _ hxy)
    · intro D hD x hxV' y hyD hxy; exact wt.hDs_noE_V D hD y hyD x (hV'sub x hxV') (hs.2 _ _ hxy)
  -- Helper: boundary count inside S for U', V', D
  let NS (C : List (Fin n)) : List (Fin n) := wt.S.filter (fun s => C.any (fun y => adjB G s y))
  have hNS_U' : (if 2 ≤ wt.U.length then k - 1 else k + p0 - 1) ≤ (NS U').length := by
    by_cases h2 : 2 ≤ wt.U.length
    · rw [ite_eq_left h2]
      have hb_sub : ∀ w ∈ bdy G U', w ∈ u :: NS U' := fun w hw => by
        obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff G U' w).mp hw
        have hyU := hU'sub y hy
        by_cases hwu : w = u
        · exact hwu ▸ List.mem_cons_self
        · have hwS : w ∈ wt.S := by
            by_cases hwU : w ∈ wt.U
            · have : w ∈ wt.U.erase u := (List.mem_erase_of_ne hwu).mpr hwU
              exact False.elim (hwn (by unfold U'; rwa [ite_eq_left h2]))
            · rcases wt.hbdyU w ((mem_bdy_iff G wt.U w).mpr ⟨hwU, y, hyU, hyw⟩) with hwu_v | hS
              · have hne_yu : y ≠ u := fun e => by subst e; unfold U' at hy; rw [ite_eq_left h2] at hy; exact List.Nodup.not_mem_erase wt.hUn hy
                exact False.elim (hne_yu (wt.hUV_only_e y hyU w (hwu_v ▸ wt.hvV) hyw).1)
              · exact hS
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨y, hy, (adjB_iff G w y).mpr (hs.2 _ _ hyw)⟩⟩)
      obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil V' hV'ne
      have hge := hmin (u :: NS U') ⟨List.nodup_cons.mpr ⟨fun h => wt.hU_S u wt.huU (List.mem_filter.mp h).1, wt.hSn.filter _⟩,
        atLeast_le_comps_exact hs (complL_nodup _) (adjB_iff G) (fun w => (mem_complL_iff _ w).symm)
          (atLeast_two_of_sep hs hU'ne (fun h => wt.hUV_disj v0 (hU'sub v0 h) (hV'sub v0 hv0))
            (fun h => by rcases List.mem_cons.mp h with h1 | h'; exact wt.hUV_disj u wt.huU (hV'sub u (h1 ▸ hv0)); exact wt.hV_S v0 (hV'sub v0 hv0) (List.mem_filter.mp h').1)
            (fun a ha h => by rcases List.mem_cons.mp h with h1 | h'; rw [h1] at ha; unfold U' at ha; rw [ite_eq_left h2] at ha; exact List.Nodup.not_mem_erase wt.hUn ha; exact wt.hU_S a (hU'sub a ha) (List.mem_filter.mp h').1)
            hb_sub)⟩
      simp only [List.length_cons] at hge; omega
    · rw [ite_eq_right h2]
      have hU_eq : ∀ y ∈ wt.U, y = u := fun y hy => Classical.byContradiction (fun hne => by
        have := nodup_len_le_of_subset (ys := wt.U) (by simp [Ne.symm hne] : ([u, y] : List (Fin n)).Nodup)
          (fun z hz => by rcases List.mem_cons.mp hz with hz1 | hz2; rw [hz1]; exact wt.huU; rw [List.mem_singleton.mp hz2]; exact hy)
        simp at this; omega)
      have hsub_n : ∀ w ∈ nbrs G u, w ∈ v :: NS U' := fun w hw => by
        have huw := (mem_nbrs_iff G u w).mp hw
        by_cases hwv : w = v
        · exact hwv ▸ List.mem_cons_self
        · have hwS : w ∈ wt.S := by
            have hw_notU : w ∉ wt.U := fun h => hs.1 u (hU_eq w h ▸ huw)
            rcases wt.hbdyU w ((mem_bdy_iff G wt.U w).mpr ⟨hw_notU, u, wt.huU, huw⟩) with rfl | hS
            · exact False.elim (hwv rfl)
            · exact hS
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨u, by unfold U'; rw [ite_eq_right h2]; exact wt.huU, (adjB_iff G w u).mpr (hs.2 _ _ huw)⟩⟩)
      have hle := nodup_len_le_of_subset (nbrs_nodup G u) hsub_n
      have := minDeg_le_Deg (G := G) u; rw [deg_eq_nbrs_len] at this
      simp only [List.length_cons] at hle; omega
  have hNS_V' : (if 2 ≤ wt.V.length then k - 1 else k + p0 - 1) ≤ (NS V').length := by
    by_cases h2 : 2 ≤ wt.V.length
    · rw [ite_eq_left h2]
      have hb_sub : ∀ w ∈ bdy G V', w ∈ v :: NS V' := fun w hw => by
        obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff G V' w).mp hw
        have hyV := hV'sub y hy
        by_cases hwv : w = v
        · exact hwv ▸ List.mem_cons_self
        · have hwS : w ∈ wt.S := by
            by_cases hwV : w ∈ wt.V
            · exact False.elim (hwn (by unfold V'; rw [ite_eq_left h2]; exact (List.mem_erase_of_ne hwv).mpr hwV))
            · rcases wt.hbdyV w ((mem_bdy_iff G wt.V w).mpr ⟨hwV, y, hyV, hyw⟩) with hwu_v | hS
              · have hne_yv : y ≠ v := fun e => by subst e; unfold V' at hy; rw [ite_eq_left h2] at hy; exact List.Nodup.not_mem_erase wt.hVn hy
                exact False.elim (hne_yv (wt.hUV_only_e w (hwu_v ▸ wt.huU) y hyV (hs.2 _ _ hyw)).2)
              · exact hS
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨y, hy, (adjB_iff G w y).mpr (hs.2 _ _ hyw)⟩⟩)
      obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil U' hU'ne
      have hge := hmin (v :: NS V') ⟨List.nodup_cons.mpr ⟨fun h => wt.hV_S v wt.hvV (List.mem_filter.mp h).1, wt.hSn.filter _⟩,
        atLeast_le_comps_exact hs (complL_nodup _) (adjB_iff G) (fun w => (mem_complL_iff _ w).symm)
          (atLeast_two_of_sep hs hV'ne (fun h => wt.hUV_disj u0 (hU'sub u0 hu0) (hV'sub u0 h))
            (fun h => by rcases List.mem_cons.mp h with h1 | h'; exact wt.hUV_disj v (hU'sub v (h1 ▸ hu0)) wt.hvV; exact wt.hU_S u0 (hU'sub u0 hu0) (List.mem_filter.mp h').1)
            (fun a ha h => by rcases List.mem_cons.mp h with h1 | h'; rw [h1] at ha; unfold V' at ha; rw [ite_eq_left h2] at ha; exact List.Nodup.not_mem_erase wt.hVn ha; exact wt.hV_S a (hV'sub a ha) (List.mem_filter.mp h').1)
            hb_sub)⟩
      simp only [List.length_cons] at hge; omega
    · rw [ite_eq_right h2]
      have hV_eq : ∀ y ∈ wt.V, y = v := fun y hy => Classical.byContradiction (fun hne => by
        have := nodup_len_le_of_subset (ys := wt.V) (by simp [Ne.symm hne] : ([v, y] : List (Fin n)).Nodup)
          (fun z hz => by rcases List.mem_cons.mp hz with hz1 | hz2; rw [hz1]; exact wt.hvV; rw [List.mem_singleton.mp hz2]; exact hy)
        simp at this; omega)
      have hsub_n : ∀ w ∈ nbrs G v, w ∈ u :: NS V' := fun w hw => by
        have hvw := (mem_nbrs_iff G v w).mp hw
        by_cases hwu : w = u
        · exact hwu ▸ List.mem_cons_self
        · have hwS : w ∈ wt.S := by
            have hw_notV : w ∉ wt.V := fun h => hs.1 v (hV_eq w h ▸ hvw)
            rcases wt.hbdyV w ((mem_bdy_iff G wt.V w).mpr ⟨hw_notV, v, wt.hvV, hvw⟩) with rfl | hS
            · exact False.elim (hwu rfl)
            · exact hS
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨v, by unfold V'; rw [ite_eq_right h2]; exact wt.hvV, (adjB_iff G w v).mpr (hs.2 _ _ hvw)⟩⟩)
      have hle := nodup_len_le_of_subset (nbrs_nodup G v) hsub_n
      have := minDeg_le_Deg (G := G) v; rw [deg_eq_nbrs_len] at this
      simp only [List.length_cons] at hle; omega
  have hNS_D : ∀ D ∈ wt.Ds, k ≤ (NS D).length := fun D hD => by
    have heq := nodup_len_eq_of_iff (wt.hSn.filter (fun s => D.any (fun y => adjB G s y))) (bdy_nodup G D) (fun s => by
      simp only [List.mem_filter, List.any_eq_true, adjB_iff, mem_bdy_iff]
      constructor
      · rintro ⟨hsS, y, hyD, hsy⟩; exact ⟨fun h => wt.hDs_S D hD s h hsS, y, hyD, hs.2 _ _ hsy⟩
      · rintro ⟨hsD, y, hyD, hys⟩; exact ⟨wt.hbdyD D hD s ((mem_bdy_iff G D s).mpr ⟨hsD, y, hyD, hys⟩), y, hyD, hs.2 _ _ hys⟩)
    rw [heq]
    exact cut_bdy_ge_k hs hmin (wt.hDs_ne D hD) (fun h => wt.hDs_U D hD u h wt.huU)
      (fun h => wt.hU_S u wt.huU (wt.hbdyD D hD u h))
  have hsum_all := sum_bdy_in_eq_sum_deg_to hs allSets wt.S
  have hdeg_le2 : ∀ s ∈ wt.S, (allSets.filter (fun C => C.any (fun y => adjB G s y))).length ≤ 2 :=
    fun s _ => claw_at_most_two_sets hcf allSets hpw_disj hpw_noE s
  have hsum_ub : (allSets.map (fun C => (NS C).length)).sum ≤ 2 * wt.S.length := by
    calc (allSets.map (fun C => (NS C).length)).sum
        = (wt.S.map (fun s => (allSets.filter (fun C => C.any (fun y => adjB G s y))).length)).sum := hsum_all
      _ ≤ (wt.S.map (fun _ => 2)).sum := sum_map_le _ _ hdeg_le2
      _ = 2 * wt.S.length := sum_map_const 2
  have hsum_Ds : k * wt.Ds.length ≤ (wt.Ds.map (fun D => (NS D).length)).sum := by
    calc k * wt.Ds.length = (wt.Ds.map (fun _ => k)).sum := (sum_map_const k).symm
      _ ≤ (wt.Ds.map (fun D => (NS D).length)).sum := sum_map_le _ _ hNS_D
  have hsum_expand : (allSets.map (fun C => (NS C).length)).sum =
      (NS U').length + (NS V').length + (wt.Ds.map (fun D => (NS D).length)).sum := by
    change ((U' :: V' :: wt.Ds).map _).sum = _; simp only [List.map_cons, List.sum_cons]; omega
  -- No mixed split: both |U| >= 2 and |V| >= 2
  have h2U_2V : 2 ≤ wt.U.length ∧ 2 ≤ wt.V.length := by
    have hmixed : k + 2 * p0 < (k + p0 - 1) + (k - 1) := by
      rcases hk_par with rfl | rfl
      · have := hp_odd rfl; omega
      · omega
    rcases hmax with h2U | h2V
    · refine ⟨h2U, Classical.byContradiction (fun hnV => ?_)⟩
      simp only [h2U, hnV, ↓reduceIte] at hNS_U' hNS_V'; have := wt.hS_le; omega
    · refine ⟨Classical.byContradiction (fun hnU => ?_), h2V⟩
      simp only [hnU, h2V, ↓reduceIte] at hNS_U' hNS_V'; have := wt.hS_le; omega
  obtain ⟨h2U, h2V⟩ := h2U_2V
  simp only [h2U, h2V, ↓reduceIte] at hNS_U' hNS_V'
  -- Excess + deficit <= 2*p0 + 2 - k <= 1
  let slack := (k + 2 * p0) - 2 * (k - 1)
  have hslack : slack ≤ 1 := by rcases hk_par with rfl | rfl <;> omega
  have h_ex_def : ((NS U').length - (k - 1)) + ((NS V').length - (k - 1)) +
      (wt.Ds.map (fun D => (NS D).length - k)).sum +
      (wt.S.map (fun s => 2 - (allSets.filter (fun C => C.any (fun y => adjB G s y))).length)).sum ≤ slack := by
    have hD_ex : (wt.Ds.map (fun D => (NS D).length - k)).sum + k * wt.Ds.length =
        (wt.Ds.map (fun D => (NS D).length)).sum := by
      rw [← sum_map_const (xs := wt.Ds) k, ← sum_map_add]
      apply congrArg List.sum; apply List.map_congr_left; intro D hD; have := hNS_D D hD; omega
    have hS_def : (wt.S.map (fun s => 2 - (allSets.filter (fun C => C.any (fun y => adjB G s y))).length)).sum +
        (wt.S.map (fun s => (allSets.filter (fun C => C.any (fun y => adjB G s y))).length)).sum = 2 * wt.S.length := by
      rw [← sum_map_add]
      have : wt.S.map (fun s => (2 - (allSets.filter (fun C => C.any (fun y => adjB G s y))).length) +
          (allSets.filter (fun C => C.any (fun y => adjB G s y))).length) = wt.S.map (fun _ => 2) := by
        apply List.map_congr_left; intro s hs'; have := hdeg_le2 s hs'; omega
      rw [this, sum_map_const]
    have hS_def' : (wt.S.map (fun s => 2 - (allSets.filter (fun C => C.any (fun y => adjB G s y))).length)).sum +
        (allSets.map (fun C => (NS C).length)).sum = 2 * wt.S.length := by
      rw [← hS_def, hsum_all]
    have := wt.hS_le
    have h2_eq : k + 2 * p0 = 2 * (k - 1) + slack := by
      rcases hk_par with rfl | rfl <;> (dsimp [slack]; omega)
    omega
  -- Helper: zero excess on U' gives Marked u, on V' gives Marked v, on D gives Marked s for s ∈ NS D
  have hmk_U : (NS U').length = k - 1 → Marked G k u ∧ ∀ s ∈ NS U', Marked G k s := fun heq => by
    obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil V' hV'ne
    have hcut_U : IsCut G (u :: NS U') := ⟨List.nodup_cons.mpr ⟨fun h => wt.hU_S u wt.huU (List.mem_filter.mp h).1, wt.hSn.filter _⟩,
      atLeast_le_comps_exact hs (complL_nodup _) (adjB_iff G) (fun w => (mem_complL_iff _ w).symm)
        (atLeast_two_of_sep hs hU'ne (fun h => wt.hUV_disj v0 (hU'sub v0 h) (hV'sub v0 hv0))
          (fun h => by
            rcases List.mem_cons.mp h with h1 | h'
            · exact wt.hUV_disj u wt.huU (hV'sub u (h1 ▸ hv0))
            · exact wt.hV_S v0 (hV'sub v0 hv0) (List.mem_filter.mp h').1)
          (fun a ha h => by rcases List.mem_cons.mp h with h1 | h'; rw [h1] at ha; unfold U' at ha; rw [ite_eq_left h2U] at ha; exact List.Nodup.not_mem_erase wt.hUn ha; exact wt.hU_S a (hU'sub a ha) (List.mem_filter.mp h').1)
          (fun w hw => by
            obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff G U' w).mp hw
            have hyU := hU'sub y hy
            by_cases hwu : w = u
            · exact hwu ▸ List.mem_cons_self
            · have hwS : w ∈ wt.S := by
                by_cases hwU : w ∈ wt.U
                · exact False.elim (hwn (by unfold U'; rw [ite_eq_left h2U]; exact (List.mem_erase_of_ne hwu).mpr hwU))
                · rcases wt.hbdyU w ((mem_bdy_iff G wt.U w).mpr ⟨hwU, y, hyU, hyw⟩) with h1 | hS
                  · exact False.elim (by unfold U' at hy; rw [ite_eq_left h2U] at hy; exact List.Nodup.not_mem_erase wt.hUn ((wt.hUV_only_e y hyU w (h1 ▸ wt.hvV) hyw).1 ▸ hy))
                  · exact hS
              exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨y, hy, (adjB_iff G w y).mpr (hs.2 _ _ hyw)⟩⟩)))⟩
    have hlen : (u :: NS U').length = k := by simp only [List.length_cons, heq]; have := hNS_U'; omega
    exact ⟨⟨u :: NS U', hcut_U, hlen, List.mem_cons_self⟩, fun s hs' => ⟨u :: NS U', hcut_U, hlen, List.mem_cons_of_mem _ hs'⟩⟩
  have hmk_V : (NS V').length = k - 1 → Marked G k v ∧ ∀ s ∈ NS V', Marked G k s := fun heq => by
    obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil U' hU'ne
    have hcut_V : IsCut G (v :: NS V') := ⟨List.nodup_cons.mpr ⟨fun h => wt.hV_S v wt.hvV (List.mem_filter.mp h).1, wt.hSn.filter _⟩,
      atLeast_le_comps_exact hs (complL_nodup _) (adjB_iff G) (fun w => (mem_complL_iff _ w).symm)
        (atLeast_two_of_sep hs hV'ne (fun h => wt.hUV_disj u0 (hU'sub u0 hu0) (hV'sub u0 h))
          (fun h => by
            rcases List.mem_cons.mp h with h1 | h'
            · exact wt.hUV_disj v (hU'sub v (h1 ▸ hu0)) wt.hvV
            · exact wt.hU_S u0 (hU'sub u0 hu0) (List.mem_filter.mp h').1)
          (fun a ha h => by rcases List.mem_cons.mp h with h1 | h'; rw [h1] at ha; unfold V' at ha; rw [ite_eq_left h2V] at ha; exact List.Nodup.not_mem_erase wt.hVn ha; exact wt.hV_S a (hV'sub a ha) (List.mem_filter.mp h').1)
          (fun w hw => by
            obtain ⟨hwn, y, hy, hyw⟩ := (mem_bdy_iff G V' w).mp hw
            have hyV := hV'sub y hy
            by_cases hwv : w = v
            · exact hwv ▸ List.mem_cons_self
            · have hwS : w ∈ wt.S := by
                by_cases hwV : w ∈ wt.V
                · exact False.elim (hwn (by unfold V'; rw [ite_eq_left h2V]; exact (List.mem_erase_of_ne hwv).mpr hwV))
                · rcases wt.hbdyV w ((mem_bdy_iff G wt.V w).mpr ⟨hwV, y, hyV, hyw⟩) with h1 | hS
                  · exact False.elim (by unfold V' at hy; rw [ite_eq_left h2V] at hy; exact List.Nodup.not_mem_erase wt.hVn ((wt.hUV_only_e w (h1 ▸ wt.huU) y hyV (hs.2 _ _ hyw)).2 ▸ hy))
                  · exact hS
              exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hwS, List.any_eq_true.mpr ⟨y, hy, (adjB_iff G w y).mpr (hs.2 _ _ hyw)⟩⟩)))⟩
    have hlen : (v :: NS V').length = k := by simp only [List.length_cons, heq]; have := hNS_V'; omega
    exact ⟨⟨v :: NS V', hcut_V, hlen, List.mem_cons_self⟩, fun s hs' => ⟨v :: NS V', hcut_V, hlen, List.mem_cons_of_mem _ hs'⟩⟩
  have hmk_D : ∀ D ∈ wt.Ds, (NS D).length = k → ∀ s ∈ NS D, Marked G k s := fun D hD heq s hs' => by
    have hcut_D : IsCut G (NS D) := ⟨wt.hSn.filter _,
      atLeast_le_comps_exact hs (complL_nodup _) (adjB_iff G) (fun w => (mem_complL_iff _ w).symm)
        (atLeast_two_of_sep hs (wt.hDs_ne D hD) (fun h => wt.hDs_U D hD u h wt.huU)
          (fun h => wt.hU_S u wt.huU (List.mem_filter.mp h).1)
          (fun a ha h => wt.hDs_S D hD a ha (List.mem_filter.mp h).1)
          (fun w hw => by
            obtain ⟨_, y, hy, hyw⟩ := (mem_bdy_iff G D w).mp hw
            exact List.mem_filter.mpr ⟨wt.hbdyD D hD w hw, List.any_eq_true.mpr ⟨y, hy, (adjB_iff G w y).mpr (hs.2 _ _ hyw)⟩⟩))⟩
    exact ⟨NS D, hcut_D, heq, hs'⟩
  have hmk_uv : Marked G k u ∨ Marked G k v := by
    by_cases hU0 : (NS U').length = k - 1
    · exact .inl (hmk_U hU0).1
    · have hV0 : (NS V').length = k - 1 := by omega
      exact .inr (hmk_V hV0).1
  refine ⟨h2U, h2V, hmk_uv, fun s hsS => ?_⟩
  let hit := allSets.filter (fun C => C.any (fun y => adjB G s y))
  have hdef_le : 2 - hit.length ≤ (wt.S.map (fun t => 2 - (allSets.filter (fun C => C.any (fun y => adjB G t y))).length)).sum := by
    have haux : ∀ (xs : List (Fin n)) (f : Fin n → Nat), s ∈ xs → f s ≤ (xs.map f).sum := fun xs f hm => by
      induction xs with
      | nil => cases hm
      | cons a r ih =>
        rcases List.mem_cons.mp hm with h1 | hr
        · rw [h1]; simp
        · simp only [List.map_cons, List.sum_cons]; have := ih hr; omega
    exact haux wt.S (fun t => 2 - (allSets.filter (fun C => C.any (fun y => adjB G t y))).length) hsS
  have hhit_ge1 : 1 ≤ hit.length := by omega
  have hex_zero : ∃ C ∈ hit, (if C = U' then (NS C).length - (k - 1) else if C = V' then (NS C).length - (k - 1) else (NS C).length - k) = 0 := by
    let exF : List (Fin n) → Nat := fun C =>
      if C = U' then (NS C).length - (k - 1) else if C = V' then (NS C).length - (k - 1) else (NS C).length - k
    have hsum_all_ex : (allSets.map exF).sum =
        ((NS U').length - (k - 1)) + ((NS V').length - (k - 1)) + (wt.Ds.map (fun D => (NS D).length - k)).sum := by
      have hU'neV' : U' ≠ V' := fun e => by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil U' hU'ne
        exact wt.hUV_disj x (hU'sub x hx) (hV'sub x (e ▸ hx))
      have hD_ex : wt.Ds.map exF = wt.Ds.map (fun D => (NS D).length - k) := by
        apply List.map_congr_left; intro D hD
        have hDU : D ≠ U' := fun e => by
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil D (wt.hDs_ne D hD)
          exact wt.hDs_U D hD x hx (hU'sub x (e ▸ hx))
        have hDV : D ≠ V' := fun e => by
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil D (wt.hDs_ne D hD)
          exact wt.hDs_V D hD x hx (hV'sub x (e ▸ hx))
        simp [exF, hDU, hDV]
      change ((U' :: V' :: wt.Ds).map exF).sum = _
      simp only [List.map_cons, List.sum_cons, hD_ex]
      simp [exF, hU'neV'.symm]; omega
    have hhit_ex_le : (hit.map exF).sum ≤ (allSets.map exF).sum := by
      have hsp := sum_map_filter_split (xs := allSets) (fun C => C.any (fun y => adjB G s y)) exF
      change (allSets.map exF).sum = (hit.map exF).sum + _ at hsp; omega
    have hhit_ex_bound : (hit.map exF).sum + (2 - hit.length) ≤ 1 := by omega
    apply Classical.byContradiction; intro hno
    have hge1 : ∀ C ∈ hit, 1 ≤ exF C := fun C hC => Nat.pos_of_ne_zero (fun h0 => hno ⟨C, hC, h0⟩)
    have hsum_ge := sum_map_le (xs := hit) (fun _ => 1) exF hge1
    rw [sum_map_const] at hsum_ge; omega
  obtain ⟨C, hChit, hCex⟩ := hex_zero
  have hCm : C ∈ allSets := (List.mem_filter.mp hChit).1
  have hsNC : s ∈ NS C := List.mem_filter.mpr ⟨hsS, (List.mem_filter.mp hChit).2⟩
  rcases List.mem_cons.mp hCm with h1 | hCm'
  · rw [h1] at hCex hsNC; simp only [↓reduceIte] at hCex
    exact (hmk_U (by omega)).2 s hsNC
  · rcases List.mem_cons.mp hCm' with h2 | hD
    · rw [h2] at hCex hsNC
      have hneUV' : V' ≠ U' := fun e => by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil V' hV'ne
        exact wt.hUV_disj x (hU'sub x (e ▸ hx)) (hV'sub x hx)
      simp only [hneUV', ↓reduceIte] at hCex
      exact (hmk_V (by omega)).2 s hsNC
    · have hDU : C ≠ U' := fun e => by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil C (wt.hDs_ne C hD)
        exact wt.hDs_U C hD x hx (hU'sub x (e ▸ hx))
      have hDV : C ≠ V' := fun e => by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil C (wt.hDs_ne C hD)
        exact wt.hDs_V C hD x hx (hV'sub x (e ▸ hx))
      simp only [hDU, hDV, ↓reduceIte] at hCex
      exact hmk_D C hD (by have := hNS_D C hD; omega) s hsNC

/-- Pair-witness neighborhood `W = N({u, v}) = (N(u) ∪ N(v)) \ {u, v}`. -/
def pairW (G : Rel n) (u v : Fin n) : List (Fin n) :=
  diffL (unionL (nbrs G u) (nbrs G v)) [u, v]

theorem pairW_nodup (G : Rel n) (u v : Fin n) : (pairW G u v).Nodup := diffL_nodup _ _

theorem mem_pairW_iff (G : Rel n) (u v w : Fin n) :
    w ∈ pairW G u v ↔ (G u w ∨ G v w) ∧ w ≠ u ∧ w ≠ v := by
  simp [pairW, mem_diffL_iff, mem_unionL_iff, mem_nbrs_iff]

theorem pairW_len_add_2 {G : Rel n} (hs : Simple G) {u v : Fin n} (huv : G u v) :
    (pairW G u v).length + 2 = (unionL (cNbrs G u) (cNbrs G v)).length := by
  have hne : u ≠ v := fun e => hs.1 u (e ▸ huv)
  have hdisj : ∀ x ∈ pairW G u v, ∀ y ∈ [u, v], x ≠ y := fun x hx y hm e => by
    have ⟨_, h1, h2⟩ := (mem_pairW_iff G u v x).mp hx
    subst e; simp at hm; rcases hm with rfl | rfl; exact h1 rfl; exact h2 rfl
  have heq := nodup_len_eq_of_iff (unionL_nodup (cNbrs G u) (cNbrs G v))
    (List.nodup_append.mpr ⟨pairW_nodup G u v, by simp [hne], hdisj⟩)
    (fun w => by
      simp only [mem_unionL_iff, mem_cNbrs_iff, List.mem_append, mem_pairW_iff, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h | h1) | (h | h2))
        · exact .inr (.inl h)
        · by_cases hwv : w = v
          · exact .inr (.inr hwv)
          · exact .inl ⟨.inl h1, fun e => hs.1 u (e ▸ h1), hwv⟩
        · exact .inr (.inr h)
        · by_cases hwu : w = u
          · exact .inr (.inl hwu)
          · exact .inl ⟨.inr h2, hwu, fun e => hs.1 v (e ▸ h2)⟩
      · rintro (⟨h1 | h2, _, _⟩ | h | h)
        · exact .inl (.inr h1)
        · exact .inr (.inr h2)
        · exact .inl (.inl h)
        · exact .inr (.inl h))
  rw [List.length_append] at heq; simp at heq; exact heq.symm

/-- Lemma 3.1(ii): pair witness bounds, marking at equality, and `|W ∩ N(D_i)| <= k - 1`. -/
theorem witness_pair {G : Rel n} (hs : Simple G) (hcf : IsClawFree G) {k p0 : Nat} (hp1 : 1 ≤ p0)
    (ht : Tough G k 2) (hmin : ∀ W : List (Fin n), IsCut G W → k ≤ W.length)
    (hδ : k + p0 ≤ minDeg G) {u v : Fin n} (huv : G u v)
    (wt : EdgeWitness G k p0 u v) (hU1 : wt.U.length = 1) (hV1 : wt.V.length = 1) :
    let W := pairW G u v
    let Q := W.filter (fun z => wt.Ds.all (fun D => !D.any (fun y => adjB G z y)))
    1 ≤ wt.Ds.length ∧
    (∀ z ∈ W, z ∈ wt.S) ∧
    W.length + Q.length + (wt.Ds.map (fun D => (bdy G D).length - k)).sum ≤ k + 2 * p0 ∧
    (W.length + Q.length = k + 2 * p0 → ∀ z ∈ W, z ∉ Q → Marked G k z) ∧
    (k + p0 < W.length → ∀ D ∈ wt.Ds, (interL W (bdy G D)).length ≤ k - 1) := by
  let W := pairW G u v
  let Q := W.filter (fun z => wt.Ds.all (fun D => !D.any (fun y => adjB G z y)))
  have hU_eq : ∀ x ∈ wt.U, x = u := fun x hx => Classical.byContradiction (fun hne => by
    have := nodup_len_le_of_subset (ys := wt.U) (by simp [Ne.symm hne] : ([u, x] : List (Fin n)).Nodup)
      (fun z hz => by rcases List.mem_cons.mp hz with hz1 | hz2; rw [hz1]; exact wt.huU; rw [List.mem_singleton.mp hz2]; exact hx)
    simp at this; omega)
  have hV_eq : ∀ x ∈ wt.V, x = v := fun x hx => Classical.byContradiction (fun hne => by
    have := nodup_len_le_of_subset (ys := wt.V) (by simp [Ne.symm hne] : ([v, x] : List (Fin n)).Nodup)
      (fun z hz => by rcases List.mem_cons.mp hz with hz1 | hz2; rw [hz1]; exact wt.hvV; rw [List.mem_singleton.mp hz2]; exact hx)
    simp at this; omega)
  have hW_sub_S : ∀ z ∈ W, z ∈ wt.S := fun z hz => by
    obtain ⟨h1 | h2, hzu, hzv⟩ := (mem_pairW_iff G u v z).mp hz
    · rcases wt.hbdyU z ((mem_bdy_iff G wt.U z).mpr ⟨fun h => hzu (hU_eq z h), u, wt.huU, h1⟩) with rfl | hS
      · exact False.elim (hzv rfl)
      · exact hS
    · rcases wt.hbdyV z ((mem_bdy_iff G wt.V z).mpr ⟨fun h => hzv (hV_eq z h), v, wt.hvV, h2⟩) with rfl | hS
      · exact False.elim (hzu rfl)
      · exact hS
  have hW_ge : k + p0 - 1 ≤ W.length := by
    have hsub : ∀ x ∈ (nbrs G u).erase v, x ∈ W := fun x hx => by
      have hxv : x ≠ v := fun e => by subst e; exact List.Nodup.not_mem_erase (nbrs_nodup G u) hx
      have hux := (mem_nbrs_iff G u x).mp (List.mem_of_mem_erase hx)
      exact (mem_pairW_iff G u v x).mpr ⟨.inl hux, fun e => hs.1 u (e ▸ hux), hxv⟩
    have hle := nodup_len_le_of_subset ((nbrs_nodup G u).erase v) hsub
    have hvm : v ∈ nbrs G u := (mem_nbrs_iff G u v).mpr huv
    rw [List.length_erase_of_mem hvm] at hle
    have := minDeg_le_Deg (G := G) u; rw [deg_eq_nbrs_len] at this
    change ((nbrs G u).length - 1) ≤ W.length at hle
    omega
  have hD_ge1 : 1 ≤ wt.Ds.length := by
    apply Classical.byContradiction; intro h0
    have hW_le : W.length ≤ wt.S.length := nodup_len_le_of_subset (pairW_nodup G u v) hW_sub_S
    have := wt.hS_lt; have hde : wt.Ds.length = 0 := by omega
    rw [hde] at this; omega
  have hD_bdy_ge : ∀ D ∈ wt.Ds, k ≤ (bdy G D).length := fun D hD =>
    cut_bdy_ge_k hs hmin (wt.hDs_ne D hD) (fun h => wt.hDs_U D hD u h wt.huU)
      (fun h => wt.hU_S u wt.huU (wt.hbdyD D hD u h))
  -- Incidence count over D ∈ Ds and s ∈ S
  have hsum_eq := sum_bdy_in_eq_sum_deg_to hs wt.Ds wt.S
  have hLHS : (wt.Ds.map (fun D => (wt.S.filter (fun s => D.any (fun y => adjB G s y))).length)).sum =
      k * wt.Ds.length + (wt.Ds.map (fun D => (bdy G D).length - k)).sum := by
    have h1 : wt.Ds.map (fun D => (wt.S.filter (fun s => D.any (fun y => adjB G s y))).length) =
        wt.Ds.map (fun D => k + ((bdy G D).length - k)) := by
      apply List.map_congr_left; intro D hD
      have heq := nodup_len_eq_of_iff (wt.hSn.filter (fun s => D.any (fun y => adjB G s y))) (bdy_nodup G D) (fun s => by
        simp only [List.mem_filter, List.any_eq_true, adjB_iff, mem_bdy_iff]
        constructor
        · rintro ⟨hsS, y, hyD, hsy⟩; exact ⟨fun h => wt.hDs_S D hD s h hsS, y, hyD, hs.2 _ _ hsy⟩
        · rintro ⟨hsD, y, hyD, hys⟩; exact ⟨wt.hbdyD D hD s ((mem_bdy_iff G D s).mpr ⟨hsD, y, hyD, hys⟩), y, hyD, hs.2 _ _ hys⟩)
      have := hD_bdy_ge D hD; omega
    rw [h1, sum_map_add, sum_map_const]
  -- Bound deg_to(s) <= 0 for s ∈ Q, <= 1 for s ∈ W \ Q, <= 2 for s ∈ S \ W
  have hdeg_W_le1 : ∀ s ∈ W, (wt.Ds.filter (fun D => D.any (fun y => adjB G s y))).length ≤ 1 := fun s hsW => by
    let allSets := [u, v] :: wt.Ds
    have hpw_d : allSets.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, x ∉ C₂) :=
      List.pairwise_cons.mpr ⟨fun D hD x hx hxD => by
        rcases List.mem_cons.mp hx with h1 | h2
        · exact wt.hDs_U D hD x hxD (h1 ▸ wt.huU)
        · exact wt.hDs_V D hD x hxD (List.mem_singleton.mp h2 ▸ wt.hvV),
        wt.hDs_pw⟩
    have hpw_e : allSets.Pairwise (fun C₁ C₂ => ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ G x y) :=
      List.pairwise_cons.mpr ⟨fun D hD x hx y hy hxy => by
        rcases List.mem_cons.mp hx with h1 | h2
        · exact wt.hDs_noE_U D hD y hy x (h1 ▸ wt.huU) (hs.2 _ _ hxy)
        · exact wt.hDs_noE_V D hD y hy x (List.mem_singleton.mp h2 ▸ wt.hvV) (hs.2 _ _ hxy), wt.hDs_noE_D⟩
    have h2 := claw_at_most_two_sets hcf allSets hpw_d hpw_e s
    have hhit_uv : ([u, v] : List (Fin n)).any (fun y => adjB G s y) = true := by
      obtain ⟨h1 | h2, _, _⟩ := (mem_pairW_iff G u v s).mp hsW
      · exact List.any_eq_true.mpr ⟨u, by simp, (adjB_iff G s u).mpr (hs.2 _ _ h1)⟩
      · exact List.any_eq_true.mpr ⟨v, by simp, (adjB_iff G s v).mpr (hs.2 _ _ h2)⟩
    change (([u, v] :: wt.Ds).filter _).length ≤ 2 at h2
    simp only [List.filter_cons, hhit_uv, ↓reduceIte, List.length_cons] at h2; omega
  let f : Fin n → Nat := fun s => (wt.Ds.filter (fun D => D.any (fun y => adjB G s y))).length
  have hQ_len : (wt.S.filter (fun s => decide (s ∈ Q))).length = Q.length :=
    nodup_len_eq_of_iff (wt.hSn.filter _) ((pairW_nodup G u v).filter _) (fun s => by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hW_sub_S s (List.mem_filter.mp h).1, h⟩⟩)
  have hW_len : (wt.S.filter (fun s => decide (s ∈ W))).length = W.length :=
    nodup_len_eq_of_iff (wt.hSn.filter _) (pairW_nodup G u v) (fun s => by
      simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨hW_sub_S s h, h⟩⟩)
  have hRHS : (wt.S.map f).sum + W.length + Q.length ≤ 2 * wt.S.length := by
    have hpt : ∀ s ∈ wt.S, f s + (if s ∈ W then 1 else 0) + (if s ∈ Q then 1 else 0) ≤ 2 := fun s _ => by
      by_cases hsQ : s ∈ Q
      · have hsW : s ∈ W := (List.mem_filter.mp hsQ).1
        have hall := List.all_eq_true.mp (List.mem_filter.mp hsQ).2
        have h0 : f s = 0 := by
          unfold f; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro D hD; have := hall D hD
          cases h : D.any (fun y => adjB G s y)
          · simp
          · rw [h] at this; cases this
        simp [hsQ, hsW, h0]
      · by_cases hsW : s ∈ W
        · have := hdeg_W_le1 s hsW; simp [hsQ, hsW]; omega
        · have := claw_at_most_two_sets hcf wt.Ds wt.hDs_pw wt.hDs_noE_D s; simp [hsQ, hsW]; omega
    have hle := sum_map_le (xs := wt.S) (fun s => f s + (if s ∈ W then 1 else 0) + (if s ∈ Q then 1 else 0)) (fun _ => 2) hpt
    rw [sum_map_add, sum_map_add, sum_map_const] at hle
    have hsW_eq : (wt.S.map (fun s => if s ∈ W then 1 else 0)).sum = W.length := by
      rw [← hW_len, sum_map_filter_split (xs := wt.S) (fun s => decide (s ∈ W))]
      have h1 : (wt.S.filter (fun s => decide (s ∈ W))).map (fun s => if s ∈ W then 1 else 0) =
          (wt.S.filter (fun s => decide (s ∈ W))).map (fun _ => 1) :=
        List.map_congr_left (fun s hs' => by simp [decide_eq_true_eq.mp (List.mem_filter.mp hs').2])
      have h2 : (wt.S.filter (fun s => !decide (s ∈ W))).map (fun s => if s ∈ W then 1 else 0) =
          (wt.S.filter (fun s => !decide (s ∈ W))).map (fun _ => 0) :=
        List.map_congr_left (fun s hs' => by
          have : s ∉ W := by intro h; have := (List.mem_filter.mp hs').2; simp [h] at this
          simp [this])
      rw [h1, h2, sum_map_const, sum_map_const]; omega
    have hsQ_eq : (wt.S.map (fun s => if s ∈ Q then 1 else 0)).sum = Q.length := by
      rw [← hQ_len, sum_map_filter_split (xs := wt.S) (fun s => decide (s ∈ Q))]
      have h1 : (wt.S.filter (fun s => decide (s ∈ Q))).map (fun s => if s ∈ Q then 1 else 0) =
          (wt.S.filter (fun s => decide (s ∈ Q))).map (fun _ => 1) :=
        List.map_congr_left (fun s hs' => by simp [decide_eq_true_eq.mp (List.mem_filter.mp hs').2])
      have h2 : (wt.S.filter (fun s => !decide (s ∈ Q))).map (fun s => if s ∈ Q then 1 else 0) =
          (wt.S.filter (fun s => !decide (s ∈ Q))).map (fun _ => 0) :=
        List.map_congr_left (fun s hs' => by
          have : s ∉ Q := by intro h; have := (List.mem_filter.mp hs').2; simp [h] at this
          simp [this])
      rw [h1, h2, sum_map_const, sum_map_const]; omega
    rw [hsW_eq, hsQ_eq] at hle; omega
  have hpair : W.length + Q.length + (wt.Ds.map (fun D => (bdy G D).length - k)).sum ≤ k + 2 * p0 := by
    have := wt.hS_le; change (wt.Ds.map _).sum = (wt.S.map f).sum at hsum_eq
    change W.length + Q.length + _ ≤ k + 2 * p0 at *
    omega
  refine ⟨hD_ge1, hW_sub_S, hpair, ?_, ?_⟩
  · -- Equality W + Q = k + 2*p0 forces all r_i = 0, hence W \ Q vertices are marked
    intro heq z hzW hzQ
    change W.length + Q.length = k + 2 * p0 at heq
    have hsum_r0 : (wt.Ds.map (fun D => (bdy G D).length - k)).sum = 0 := by omega
    have hexD : ∃ D ∈ wt.Ds, D.any (fun y => adjB G z y) = true := by
      apply Classical.byContradiction; intro hno
      apply hzQ; refine List.mem_filter.mpr ⟨hzW, List.all_eq_true.mpr (fun D hD => ?_)⟩
      cases ha : D.any (fun y => adjB G z y)
      · rfl
      · exact False.elim (hno ⟨D, hD, ha⟩)
    obtain ⟨D, hDm, hhit⟩ := hexD
    have hzbdy : z ∈ bdy G D := by
      rcases List.any_eq_true.mp hhit with ⟨y, hyD, hzy⟩
      exact (mem_bdy_iff G D z).mpr ⟨fun h => wt.hDs_S D hDm z h (hW_sub_S z hzW), y, hyD, hs.2 _ _ ((adjB_iff G z y).mp hzy)⟩
    have hr0 : (bdy G D).length - k = 0 := by
      have haux : ∀ (xs : List (List (Fin n))) (g : List (Fin n) → Nat), D ∈ xs → g D ≤ (xs.map g).sum := fun xs g hm => by
        induction xs with
        | nil => cases hm
        | cons a r ih =>
          rcases List.mem_cons.mp hm with h1 | hr
          · rw [h1]; simp
          · simp only [List.map_cons, List.sum_cons]; have := ih hr; omega
      have := haux wt.Ds (fun E => (bdy G E).length - k) hDm; omega
    have hlen_D : (bdy G D).length = k := by have := hD_bdy_ge D hDm; omega
    have hcut_D : IsCut G (bdy G D) := ⟨bdy_nodup G D,
      atLeast_le_comps_exact hs (complL_nodup _) (adjB_iff G) (fun w => (mem_complL_iff _ w).symm)
        (atLeast_two_of_sep hs (wt.hDs_ne D hDm) (fun h => wt.hDs_U D hDm u h wt.huU)
          (fun h => wt.hU_S u wt.huU (wt.hbdyD D hDm u h))
          (fun a ha h => ((mem_bdy_iff G D a).mp h).1 ha) (fun _ h => h))⟩
    exact ⟨bdy G D, hcut_D, hlen_D, hzbdy⟩
  · -- w > k + p0 => |W ∩ N(D)| <= k - 1
    intro hwgt D hDm
    have hDs_ge2 : 2 ≤ wt.Ds.length := by
      apply Classical.byContradiction; intro hlt2
      have hde : wt.Ds.length = 1 := by omega
      have hW_le := nodup_len_le_of_subset (pairW_nodup G u v) hW_sub_S
      have := wt.hS_le; rw [hde] at this; omega
    let Y := interL W (bdy G D)
    by_cases hY0 : Y = []
    · change Y.length ≤ k - 1; rw [hY0]; simp
    · let S' := diffL wt.S Y
      have hY_sub_S : ∀ y ∈ Y, y ∈ wt.S := fun y hy => hW_sub_S y ((mem_interL_iff W (bdy G D) y).mp hy).1
      -- Restoring Y merges only {u,v} and D, leaving all other D' ∈ Ds \ {D} separated
      have hS'_len : S'.length + Y.length = wt.S.length := by
        have h1 := diff_add_inter_nodup (A := wt.S) (B := Y) wt.hSn
        have h2 := nodup_len_eq_of_iff (interL_nodup wt.S Y) (interL_nodup W (bdy G D)) (fun y => by
          simp only [mem_interL_iff]
          exact ⟨fun h => (mem_interL_iff W (bdy G D) y).mp h.2,
                 fun h => ⟨hY_sub_S y ((mem_interL_iff W (bdy G D) y).mpr h), (mem_interL_iff W (bdy G D) y).mpr h⟩⟩)
        change S'.length + (interL wt.S Y).length = wt.S.length at h1
        change (interL wt.S Y).length = Y.length at h2
        omega
      let others := wt.Ds.erase D
      have hDs_nd : wt.Ds.Nodup := wt.hDs_pw.imp_of_mem (fun {A B} hA _ hd e => by
        subst e; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil A (wt.hDs_ne A hA); exact hd x hx hx)
      have hno_Y_other : ∀ D' ∈ others, ∀ y ∈ Y, ∀ x ∈ D', ¬ G y x := fun D' hD' y hy x hx hyx => by
        have hne' : D' ≠ D := fun e => by subst e; exact List.Nodup.not_mem_erase hDs_nd hD'
        have hD'm := List.mem_of_mem_erase hD'
        obtain ⟨hyW, hybD⟩ := (mem_interL_iff W (bdy G D) y).mp hy
        obtain ⟨_, z, hzD, hzy⟩ := (mem_bdy_iff G D y).mp hybD
        obtain ⟨huv_y, _, _⟩ := (mem_pairW_iff G u v y).mp hyW
        obtain ⟨w0, hw0, hyw0⟩ : ∃ w0, (w0 = u ∨ w0 = v) ∧ G y w0 :=
          huv_y.elim (fun h => ⟨u, .inl rfl, hs.2 _ _ h⟩) (fun h => ⟨v, .inr rfl, hs.2 _ _ h⟩)
        have hne1 : w0 ≠ z := fun e => by rcases hw0 with h1 | h2; exact wt.hDs_U D hDm w0 (e ▸ hzD) (h1 ▸ wt.huU); exact wt.hDs_V D hDm w0 (e ▸ hzD) (h2 ▸ wt.hvV)
        have hne2 : w0 ≠ x := fun e => by rcases hw0 with h1 | h2; exact wt.hDs_U D' hD'm w0 (e ▸ hx) (h1 ▸ wt.huU); exact wt.hDs_V D' hD'm w0 (e ▸ hx) (h2 ▸ wt.hvV)
        have hne3 : z ≠ x := fun e => by subst e; exact hne' (pairwise_eq_of_mem wt.hDs_pw hD'm hDm hx hzD)
        rcases hcf y w0 z x hne1 hne2 hne3 hyw0 (hs.2 _ _ hzy) hyx with h | h | h
        · rcases hw0 with h1 | h2; exact wt.hDs_noE_U D hDm z hzD w0 (h1 ▸ wt.huU) (hs.2 _ _ h); exact wt.hDs_noE_V D hDm z hzD w0 (h2 ▸ wt.hvV) (hs.2 _ _ h)
        · rcases hw0 with h1 | h2; exact wt.hDs_noE_U D' hD'm x hx w0 (h1 ▸ wt.huU) (hs.2 _ _ h); exact wt.hDs_noE_V D' hD'm x hx w0 (h2 ▸ wt.hvV) (hs.2 _ _ h)
        · exfalso
          have hno : ∀ {A B}, A ∈ wt.Ds → B ∈ wt.Ds → A ≠ B → ∀ a ∈ A, ∀ b ∈ B, ¬ G a b :=
            fun {A B} hA hB hneAB => by
              obtain ⟨i, hi⟩ := List.mem_iff_get.mp hA
              obtain ⟨j, hj⟩ := List.mem_iff_get.mp hB
              by_cases hlt : i.val < j.val
              · have := List.pairwise_iff_getElem.mp wt.hDs_noE_D i.val j.val i.isLt j.isLt hlt
                rw [show wt.Ds[i.val]'i.isLt = A from hi, show wt.Ds[j.val]'j.isLt = B from hj] at this; exact this
              · have hgt : j.val < i.val := Classical.byContradiction (fun hge => hneAB (by rw [← hi, ← hj]; exact congrArg wt.Ds.get (Fin.ext (by omega))))
                intro a ha b hb hab
                have := List.pairwise_iff_getElem.mp wt.hDs_noE_D j.val i.val j.isLt i.isLt hgt
                rw [show wt.Ds[j.val]'j.isLt = B from hj, show wt.Ds[i.val]'i.isLt = A from hi] at this
                exact this b hb a ha (hs.2 _ _ hab)
          exact hno hDm hD'm hne'.symm z hzD x hx h
      -- Each D' ∈ others is isolated from everything outside D' ∪ S'
      have hrep : ∀ D' ∈ others, ∃ r ∈ D', r ∉ S' := fun D' hD' => by
        obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil D' (wt.hDs_ne D' (List.mem_of_mem_erase hD'))
        exact ⟨r, hr, fun h => wt.hDs_S D' (List.mem_of_mem_erase hD') r hr ((mem_diffL_iff wt.S Y r).mp h).1⟩
      have hno_reach_D' : ∀ D' ∈ others, ∀ a ∈ D', ∀ b : Fin n, b ∉ D' → ¬ Reach G S' a b := by
        intro D' hD' a ha b hb hr
        have hstay : ∀ {x y : Fin n}, Reach G S' x y → x ∈ D' → y ∈ D' := by
          intro x y hrr; induction hrr with
          | refl _ => exact id
          | @step w z _ hwz hz ih =>
            intro hxD'; apply Classical.byContradiction; intro hzn
            have hwD' := ih hxD'
            have hzS : z ∈ wt.S := wt.hbdyD D' (List.mem_of_mem_erase hD') z ((mem_bdy_iff G D' z).mpr ⟨hzn, w, hwD', hwz⟩)
            by_cases hzY : z ∈ Y
            · exact hno_Y_other D' hD' z hzY w hwD' (hs.2 _ _ hwz)
            · exact hz ((mem_diffL_iff wt.S Y z).mpr ⟨hzS, hzY⟩)
        exact hb (hstay hr ha)
      have hothers_len : others.length = wt.Ds.length - 1 := List.length_erase_of_mem hDm
      have hha : AtLeast G S' wt.Ds.length := by
        let f : Fin wt.Ds.length → Fin n := fun i =>
          if h0 : i.val = 0 then u
          else let D' := others.get ⟨i.val - 1, by omega⟩
               (hrep D' (List.get_mem others _)).choose
        refine ⟨f, fun i => ?_, fun i j hij hr => ?_⟩
        · by_cases h0 : i.val = 0
          · dsimp [f]; rw [dite_eq_left h0]; exact fun h => wt.hU_S u wt.huU ((mem_diffL_iff wt.S Y u).mp h).1
          · dsimp [f]; rw [dite_eq_right h0]; exact (hrep _ (List.get_mem others _)).choose_spec.2
        · by_cases hi0 : i.val = 0
          · have hj0 : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
            have hDj := List.get_mem others ⟨j.val - 1, by omega⟩
            have hjm := (hrep _ hDj).choose_spec.1
            have hr' := hr.rev hs
            dsimp [f] at hr'; rw [dite_eq_left hi0, dite_eq_right hj0] at hr'
            exact hno_reach_D' _ hDj _ hjm u (fun hu => wt.hDs_U _ (List.mem_of_mem_erase hDj) u hu wt.huU) hr'
          · have hDi := List.get_mem others ⟨i.val - 1, by omega⟩
            have him := (hrep _ hDi).choose_spec.1
            by_cases hj0 : j.val = 0
            · dsimp [f] at hr; rw [dite_eq_right hi0, dite_eq_left hj0] at hr
              exact hno_reach_D' _ hDi _ him u (fun hu => wt.hDs_U _ (List.mem_of_mem_erase hDi) u hu wt.huU) hr
            · have hDj := List.get_mem others ⟨j.val - 1, by omega⟩
              have hjm := (hrep _ hDj).choose_spec.1
              have hne_ij : (⟨i.val - 1, by omega⟩ : Fin others.length) ≠ ⟨j.val - 1, by omega⟩ :=
                fun e => hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega))
              have hne_D : others.get ⟨i.val - 1, by omega⟩ ≠ others.get ⟨j.val - 1, by omega⟩ :=
                fun e => hne_ij (nodup_get_eq (hDs_nd.erase D) e)
              dsimp [f] at hr; rw [dite_eq_right hi0, dite_eq_right hj0] at hr
              exact hno_reach_D' _ hDi _ him _ (fun h =>
                hne_D (pairwise_eq_of_mem wt.hDs_pw (List.mem_of_mem_erase hDi) (List.mem_of_mem_erase hDj) h hjm)) hr
      have hbd := ht S' (diffL_nodup _ _) wt.Ds.length hDs_ge2 hha
      have hlt_exp : 2 * wt.S.length < k * wt.Ds.length + 2 * k := by
        have := wt.hS_lt; rw [Nat.mul_add, Nat.mul_comm k 2] at this; exact this
      change Y.length ≤ k - 1
      omega

end WitnessSection

end ClawFree
