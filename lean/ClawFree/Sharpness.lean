module
public import ClawFree.Defs

/-! Sharpness family `G_k = K_{k+p} ⊔ K_{k+p} + M_k` (`p = ceil(k/2) - 1`, `k >= 4`)
    from Section 7 of the paper (extending Hasanvand 2025 to `k = 4`):
    simple, connected, noncomplete, claw-free, minimally `(k/2)`-tough,
    with exact minimum degree `ceil(3k/2) - 2 = k + p - 1`. -/
@[expose] public section
namespace ClawFree

def sideLen (k : Nat) : Nat := k + (k - 1) / 2

def Gsharp (k : Nat) : Rel (2 * sideLen k) := fun u v =>
  let ns := sideLen k
  u ≠ v ∧
    ((u.val < ns ∧ v.val < ns) ∨
     (ns ≤ u.val ∧ ns ≤ v.val) ∨
     (u.val < k ∧ v.val = u.val + ns) ∨
     (v.val < k ∧ u.val = v.val + ns))

theorem sideLen_props {k : Nat} (hk : 4 ≤ k) :
    let ns := sideLen k
    let p := (k - 1) / 2
    1 ≤ p ∧ k < ns ∧ 5 ≤ ns ∧ 2 * ns < 3 * k ∧ ns - 1 = (3 * k + 1) / 2 - 2 := by
  unfold sideLen; omega

theorem Gsharp_simple (k : Nat) : Simple (Gsharp k) := by
  refine ⟨fun v h => h.1 rfl, fun u v ⟨hne, h⟩ => ⟨hne.symm, ?_⟩⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h2, h1⟩
  · exact .inr (.inl ⟨h2, h1⟩)
  · exact .inr (.inr (.inr ⟨h1, h2⟩))
  · exact .inr (.inr (.inl ⟨h1, h2⟩))

theorem Gsharp_noncomplete {k : Nat} (hk : 4 ≤ k) : Noncomplete (Gsharp k) := by
  have ⟨_, hlt, _, _, _⟩ := sideLen_props hk
  let ns := sideLen k
  let a : Fin (2 * ns) := ⟨0, by omega⟩
  let b : Fin (2 * ns) := ⟨ns + 1, by omega⟩
  refine ⟨a, b, fun e => by have := congrArg Fin.val e; dsimp [a, b] at this; omega, fun ⟨_, h⟩ => ?_⟩
  rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> dsimp [a, b] at * <;> omega

theorem Gsharp_clawfree (k : Nat) : IsClawFree (Gsharp k) := by
  intro _ a b c hab hac hbc _ _ _
  let ns := sideLen k
  by_cases ha : a.val < ns <;> by_cases hb : b.val < ns <;> by_cases hc : c.val < ns
  · exact .inl ⟨hab, .inl ⟨ha, hb⟩⟩
  · exact .inl ⟨hab, .inl ⟨ha, hb⟩⟩
  · exact .inr (.inl ⟨hac, .inl ⟨ha, hc⟩⟩)
  · exact .inr (.inr ⟨hbc, .inr (.inl ⟨by omega, by omega⟩)⟩)
  · exact .inr (.inr ⟨hbc, .inl ⟨hb, hc⟩⟩)
  · exact .inr (.inl ⟨hac, .inr (.inl ⟨by omega, by omega⟩)⟩)
  · exact .inl ⟨hab, .inr (.inl ⟨by omega, by omega⟩)⟩
  · exact .inl ⟨hab, .inr (.inl ⟨by omega, by omega⟩)⟩

private theorem clique_reach {k : Nat} {X : List (Fin (2 * sideLen k))}
    {u v : Fin (2 * sideLen k)} (hu : u ∉ X) (hv : v ∉ X)
    (hsame : (u.val < sideLen k ∧ v.val < sideLen k) ∨ (sideLen k ≤ u.val ∧ sideLen k ≤ v.val)) :
    Reach (Gsharp k) X u v := by
  by_cases he : u = v
  · subst he; exact .refl hu
  · exact .step (.refl hu) ⟨he, hsame.elim .inl (fun h => .inr (.inl h))⟩ hv

theorem Gsharp_connected {k : Nat} (hk : 4 ≤ k) : Connected (Gsharp k) := by
  have ⟨_, hlt, _, _, _⟩ := sideLen_props hk
  let ns := sideLen k
  refine ⟨by omega, fun u v => ?_⟩
  let a0 : Fin (2 * ns) := ⟨0, by omega⟩
  let b0 : Fin (2 * ns) := ⟨ns, by omega⟩
  have hmatch : Gsharp k a0 b0 := ⟨fun e => by have := congrArg Fin.val e; dsimp [a0, b0] at this; omega,
    .inr (.inr (.inl ⟨by dsimp [a0]; omega, by dsimp [a0, b0]; omega⟩))⟩
  by_cases hu : u.val < ns <;> by_cases hv : v.val < ns
  · exact clique_reach (by simp) (by simp) (.inl ⟨hu, hv⟩)
  · exact (clique_reach (by simp) (by simp) (.inl ⟨hu, by dsimp [a0]; omega⟩)).trans
      ((Reach.step (.refl (by simp)) hmatch (by simp)).trans
        (clique_reach (by simp) (by simp) (.inr ⟨by dsimp [b0]; omega, by omega⟩)))
  · exact (clique_reach (by simp) (by simp) (.inr ⟨by omega, by dsimp [b0]; omega⟩)).trans
      ((Reach.step (.refl (by simp)) ((Gsharp_simple k).2 _ _ hmatch) (by simp)).trans
        (clique_reach (by simp) (by simp) (.inl ⟨by dsimp [a0]; omega, hv⟩)))
  · exact clique_reach (by simp) (by simp) (.inr ⟨by omega, by omega⟩)

theorem Gsharp_minDeg {k : Nat} (hk : 4 ≤ k) :
    minDeg (Gsharp k) = (3 * k + 1) / 2 - 2 := by
  have ⟨hp1, hlt, _, _, heq_d⟩ := sideLen_props hk
  let ns := sideLen k
  have hdeg_ge : ∀ v : Fin (2 * ns), ns - 1 ≤ Deg (Gsharp k) v := fun v => by
    rw [deg_eq_nbrs_len]
    by_cases hv : v.val < ns
    · let side := (List.finRange (2 * ns)).filter (fun w => decide (w.val < ns ∧ w ≠ v))
      have hlen : side.length = ns - 1 := by
        let allS := (List.finRange ns).map (fun i => (⟨i.val, by omega⟩ : Fin (2 * ns)))
        have hall_nd : allS.Nodup := nodup_map_inj (List.nodup_finRange ns) (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
        have hvm : v ∈ allS := List.mem_map.mpr ⟨⟨v.val, hv⟩, List.mem_finRange _, rfl⟩
        have hside_eq := nodup_len_eq_of_iff ((List.nodup_finRange (2 * ns)).filter (fun w => decide (w.val < ns ∧ w ≠ v))) (hall_nd.erase v) (fun w => by
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · rintro ⟨hw, hne⟩; exact (List.mem_erase_of_ne hne).mpr (List.mem_map.mpr ⟨⟨w.val, hw⟩, List.mem_finRange _, rfl⟩)
          · intro hw
            have hne : w ≠ v := fun e => by subst e; exact List.Nodup.not_mem_erase hall_nd hw
            rcases List.mem_map.mp (List.mem_of_mem_erase hw) with ⟨i, _, rfl⟩
            exact ⟨i.isLt, hne⟩)
        rw [List.length_erase_of_mem hvm, List.length_map, List.length_finRange] at hside_eq
        exact hside_eq
      have hle := nodup_len_le_of_subset (ys := nbrs (Gsharp k) v) ((List.nodup_finRange (2 * ns)).filter (fun w => decide (w.val < ns ∧ w ≠ v))) (fun w hw => by
        obtain ⟨hwl, hne⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hw).2
        exact (mem_nbrs_iff _ v w).mpr ⟨Ne.symm hne, .inl ⟨hv, hwl⟩⟩)
      change side.length ≤ (nbrs (Gsharp k) v).length at hle
      omega
    · let side := (List.finRange (2 * ns)).filter (fun w => decide (ns ≤ w.val ∧ w ≠ v))
      have hlen : side.length = ns - 1 := by
        let allS := (List.finRange ns).map (fun i => (⟨ns + i.val, by omega⟩ : Fin (2 * ns)))
        have hall_nd : allS.Nodup := nodup_map_inj (List.nodup_finRange ns) (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hvm : v ∈ allS := List.mem_map.mpr ⟨⟨v.val - ns, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩
        have hside_eq := nodup_len_eq_of_iff ((List.nodup_finRange (2 * ns)).filter (fun w => decide (ns ≤ w.val ∧ w ≠ v))) (hall_nd.erase v) (fun w => by
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · rintro ⟨hw, hne⟩; exact (List.mem_erase_of_ne hne).mpr (List.mem_map.mpr ⟨⟨w.val - ns, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩)
          · intro hw
            have hne : w ≠ v := fun e => by subst e; exact List.Nodup.not_mem_erase hall_nd hw
            rcases List.mem_map.mp (List.mem_of_mem_erase hw) with ⟨i, _, rfl⟩
            exact ⟨by dsimp; omega, hne⟩)
        rw [List.length_erase_of_mem hvm, List.length_map, List.length_finRange] at hside_eq
        exact hside_eq
      have hle := nodup_len_le_of_subset (ys := nbrs (Gsharp k) v) ((List.nodup_finRange (2 * ns)).filter (fun w => decide (ns ≤ w.val ∧ w ≠ v))) (fun w hw => by
        obtain ⟨hwl, hne⟩ := decide_eq_true_eq.mp (List.mem_filter.mp hw).2
        exact (mem_nbrs_iff _ v w).mpr ⟨Ne.symm hne, .inr (.inl ⟨by omega, hwl⟩)⟩)
      change side.length ≤ (nbrs (Gsharp k) v).length at hle
      omega
  have hv_unm : Deg (Gsharp k) ⟨k, by omega⟩ = ns - 1 := by
    let v : Fin (2 * ns) := ⟨k, by omega⟩
    rw [deg_eq_nbrs_len]
    let allS := (List.finRange ns).map (fun i => (⟨i.val, by omega⟩ : Fin (2 * ns)))
    have hall_nd : allS.Nodup := nodup_map_inj (List.nodup_finRange ns) (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
    have hvm : v ∈ allS := List.mem_map.mpr ⟨⟨k, hlt⟩, List.mem_finRange _, rfl⟩
    have heq := nodup_len_eq_of_iff (nbrs_nodup (Gsharp k) v) (hall_nd.erase v) (fun w => by
      rw [mem_nbrs_iff]; constructor
      · rintro ⟨hne, h⟩
        have hwl : w.val < ns := by
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> dsimp [v] at * <;> omega
        exact (List.mem_erase_of_ne hne.symm).mpr (List.mem_map.mpr ⟨⟨w.val, hwl⟩, List.mem_finRange _, rfl⟩)
      · intro hw
        have hne : w ≠ v := fun e => by subst e; exact (List.Nodup.not_mem_erase hall_nd) hw
        rcases List.mem_map.mp (List.mem_of_mem_erase hw) with ⟨i, _, rfl⟩
        exact ⟨hne.symm, .inl ⟨by dsimp [v]; exact hlt, i.isLt⟩⟩)
    rw [List.length_erase_of_mem hvm, List.length_map, List.length_finRange] at heq
    exact heq
  have hge := le_minDeg_of_forall (by omega) hdeg_ge
  have hle := minDeg_le_Deg (G := Gsharp k) ⟨k, by omega⟩
  omega

theorem Gsharp_tough {k : Nat} (hk : 4 ≤ k) : Tough (Gsharp k) k 2 := by
  have ⟨_, hlt, _, _, _⟩ := sideLen_props hk
  let ns := sideLen k
  intro X hXn c hc2 ⟨r, hr, hsep⟩
  -- Every component lies inside one side, so c = 2
  have hc_le2 : c ≤ 2 := by
    let sideOf : Fin c → Bool := fun i => decide ((r i).val < ns)
    have hinj : ∀ i j : Fin c, sideOf i = sideOf j → i = j := fun i j he =>
      Classical.byContradiction (fun hne => by
        have hsame : ((r i).val < ns ∧ (r j).val < ns) ∨ (ns ≤ (r i).val ∧ ns ≤ (r j).val) := by
          by_cases hi : (r i).val < ns <;> by_cases hj : (r j).val < ns
          · exact .inl ⟨hi, hj⟩
          · simp [sideOf, hi, hj] at he
          · simp [sideOf, hi, hj] at he
          · exact .inr ⟨by omega, by omega⟩
        exact hsep i j hne (clique_reach (hr i) (hr j) hsame))
    have hnd := nodup_map_inj (List.nodup_finRange c) hinj
    have hle := nodup_len_le_of_subset (ys := [false, true]) hnd (fun b _ => by cases b <;> simp)
    simpa using hle
  have hc_eq2 : c = 2 := by omega
  subst hc_eq2
  have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := fun e => by have := congrArg Fin.val e; simp at this
  have hboth : (∃ a : Fin (2 * ns), a.val < ns ∧ a ∉ X) ∧ (∃ b : Fin (2 * ns), ns ≤ b.val ∧ b ∉ X) := by
    by_cases h0 : (r ⟨0, by omega⟩).val < ns
    · have h1 : ns ≤ (r ⟨1, by omega⟩).val := Classical.byContradiction (fun hn =>
        hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h01 (clique_reach (hr _) (hr _) (.inl ⟨h0, by omega⟩)))
      exact ⟨⟨r ⟨0, by omega⟩, h0, hr _⟩, ⟨r ⟨1, by omega⟩, h1, hr _⟩⟩
    · have h1 : (r ⟨1, by omega⟩).val < ns := Classical.byContradiction (fun hn =>
        hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h01 (clique_reach (hr _) (hr _) (.inr ⟨by omega, by omega⟩)))
      exact ⟨⟨r ⟨1, by omega⟩, h1, hr _⟩, ⟨r ⟨0, by omega⟩, by omega, hr _⟩⟩
  obtain ⟨⟨a, ha_lt, haX⟩, ⟨b, hb_ge, hbX⟩⟩ := hboth
  -- Each matching index i in 0..k-1 has at least one endpoint in X
  have hmatch_hit : ∀ i : Fin k, (⟨i.val, by omega⟩ : Fin (2 * ns)) ∈ X ∨
      (⟨i.val + ns, by omega⟩ : Fin (2 * ns)) ∈ X := fun i =>
    Classical.byContradiction (fun hn => by
      have ⟨h1, h2⟩ : (⟨i.val, by omega⟩ : Fin (2 * ns)) ∉ X ∧ (⟨i.val + ns, by omega⟩ : Fin (2 * ns)) ∉ X :=
        ⟨fun h => hn (.inl h), fun h => hn (.inr h)⟩
      have he : Gsharp k ⟨i.val, by omega⟩ ⟨i.val + ns, by omega⟩ :=
        ⟨fun q => by have := congrArg Fin.val q; dsimp at this; omega, .inr (.inr (.inl ⟨i.isLt, rfl⟩))⟩
      have hreach := (clique_reach haX h1 (.inl ⟨ha_lt, by dsimp; omega⟩)).trans
        ((Reach.step (.refl h1) he h2).trans (clique_reach h2 hbX (.inr ⟨by dsimp; omega, hb_ge⟩)))
      by_cases h0 : (r ⟨0, by omega⟩).val < ns
      · have h1' : ns ≤ (r ⟨1, by omega⟩).val := Classical.byContradiction (fun h =>
          hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h01 (clique_reach (hr _) (hr _) (.inl ⟨h0, by omega⟩)))
        exact hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h01
          ((clique_reach (hr _) haX (.inl ⟨h0, ha_lt⟩)).trans (hreach.trans (clique_reach hbX (hr _) (.inr ⟨hb_ge, h1'⟩))))
      · have h1' : (r ⟨1, by omega⟩).val < ns := Classical.byContradiction (fun h =>
          hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h01 (clique_reach (hr _) (hr _) (.inr ⟨by omega, by omega⟩)))
        exact hsep ⟨1, by omega⟩ ⟨0, by omega⟩ h01.symm
          ((clique_reach (hr _) haX (.inl ⟨h1', ha_lt⟩)).trans (hreach.trans (clique_reach hbX (hr _) (.inr ⟨hb_ge, by omega⟩))))
    )
  let f : Fin k → Fin (2 * ns) := fun i =>
    if (⟨i.val, by omega⟩ : Fin (2 * ns)) ∈ X then ⟨i.val, by omega⟩ else ⟨i.val + ns, by omega⟩
  have hf_mem : ∀ i : Fin k, f i ∈ X := fun i => by
    unfold f; split
    · assumption
    · exact (hmatch_hit i).resolve_left ‹_›
  have hf_inj : ∀ i j : Fin k, f i = f j → i = j := fun i j he => by
    apply Fin.ext; unfold f at he
    split at he <;> split at he <;> (have hv := congrArg Fin.val he; dsimp at hv; omega)
  have hle := nodup_len_le_of_subset (ys := X) (nodup_map_inj (List.nodup_finRange k) hf_inj)
    (fun w hw => by rcases List.mem_map.mp hw with ⟨i, _, rfl⟩; exact hf_mem i)
  rw [List.length_map, List.length_finRange] at hle
  exact Nat.mul_comm k 2 ▸ Nat.mul_le_mul_left 2 hle

theorem Gsharp_attained {k : Nat} (hk : 4 ≤ k) : Attained (Gsharp k) k 2 := by
  have ⟨_, hlt, _, _, _⟩ := sideLen_props hk
  let ns := sideLen k
  let S : List (Fin (2 * ns)) := (List.finRange k).map (fun i => ⟨i.val, by omega⟩)
  have hSn : S.Nodup := nodup_map_inj (List.nodup_finRange k) (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
  have hSlen : S.length = k := by simp [S]
  have hmemS : ∀ v : Fin (2 * ns), v ∈ S ↔ v.val < k := fun v => by
    simp only [S, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact i.isLt
    · intro hv; exact ⟨⟨v.val, hv⟩, rfl⟩
  let a : Fin (2 * ns) := ⟨k, by omega⟩
  let b : Fin (2 * ns) := ⟨ns, by omega⟩
  have hno : ¬ Reach (Gsharp k) S a b := fun hr => by
    have hstay : ∀ {x y : Fin (2 * ns)}, Reach (Gsharp k) S x y → x.val < ns → y.val < ns := by
      intro x y hrr; induction hrr with
      | refl _ => exact id
      | @step v w hrv he _ ih =>
        obtain ⟨_, he'⟩ := he
        intro hv; have hvl := ih hv
        rcases he' with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h2
        · omega
        · exact False.elim (hrv.live.2 ((hmemS v).mpr h1))
        · omega
    have := hstay hr (by dsimp [a]; exact hlt); dsimp [b] at this; omega
  refine ⟨S, hSn, 2, Nat.le_refl 2,
    ⟨fun i => if i.val = 0 then a else b,
     fun i => by by_cases h : i.val = 0 <;> simp [h, hmemS, a, b] <;> omega,
     fun i j hij hr => by
       by_cases hi : i.val = 0
       · have hj : j.val ≠ 0 := fun h => hij (Fin.ext (by omega))
         simp only [hi, hj, ↓reduceIte] at hr; exact hno hr
       · have hj : j.val = 0 := by omega
         simp only [hi, hj, ↓reduceIte] at hr; exact hno (hr.rev (Gsharp_simple k))⟩,
    by rw [hSlen]; omega⟩

private theorem Gsharp_critical_match {k : Nat} (hk : 4 ≤ k) {i : Fin k} :
    ¬ Tough (deleteEdge (Gsharp k) ⟨i.val, by have := sideLen_props hk; omega⟩
      ⟨i.val + sideLen k, by have := sideLen_props hk; omega⟩) k 2 := by
  have ⟨_, hlt, _, _, _⟩ := sideLen_props hk
  let ns := sideLen k
  let ui : Fin (2 * ns) := ⟨i.val, by omega⟩
  let vi : Fin (2 * ns) := ⟨i.val + ns, by omega⟩
  let S : List (Fin (2 * ns)) := ((List.finRange k).filter (fun j => decide (j ≠ i))).map (fun j => ⟨j.val, by omega⟩)
  have hSn : S.Nodup := nodup_map_inj ((List.nodup_finRange k).filter _) (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
  have hSlen : S.length = k - 1 := by
    have hnd := List.nodup_finRange k
    have heq := nodup_len_eq_of_iff (hnd.filter (fun j => decide (j ≠ i))) (hnd.erase i) (fun j => by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨fun h => (List.mem_erase_of_ne h).mpr (List.mem_finRange j), fun h => by
        intro e; subst e; exact (List.Nodup.not_mem_erase hnd) h⟩)
    rw [List.length_erase_of_mem (List.mem_finRange i), List.length_finRange] at heq
    rw [List.length_map, heq]
  have hmemS : ∀ v : Fin (2 * ns), v ∈ S ↔ v.val < k ∧ v.val ≠ i.val := fun v => by
    simp only [S, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, fun e => hj (Fin.ext e)⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨v.val, h1⟩, fun e => h2 (congrArg Fin.val e), rfl⟩
  let a : Fin (2 * ns) := ⟨k, by omega⟩
  let b : Fin (2 * ns) := ⟨ns, by omega⟩
  have hno : ¬ Reach (deleteEdge (Gsharp k) ui vi) S a b := fun hr => by
    have hstay : ∀ {x y : Fin (2 * ns)}, Reach (deleteEdge (Gsharp k) ui vi) S x y → x.val < ns → y.val < ns := by
      intro x y hrr; induction hrr with
      | refl _ => exact id
      | @step v w hrv he _ ih =>
        obtain ⟨⟨_, he'⟩, hnd⟩ := he
        intro hv; have hvl := ih hv
        rcases he' with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact h2
        · omega
        · by_cases hvi : v.val = i.val
          · exact False.elim (hnd (.inl ⟨Fin.ext hvi, Fin.ext (by dsimp [vi]; omega)⟩))
          · exact False.elim (hrv.live.2 ((hmemS v).mpr ⟨h1, hvi⟩))
        · omega
    have := hstay hr (by dsimp [a]; exact hlt); dsimp [b] at this; omega
  intro ht
  have hsd : Simple (deleteEdge (Gsharp k) ui vi) :=
    ⟨fun v h => (Gsharp_simple k).1 v h.1, fun u v h => ⟨(Gsharp_simple k).2 u v h.1, fun d => h.2 (d.elim (fun z => .inr ⟨z.2, z.1⟩) (fun z => .inl ⟨z.2, z.1⟩))⟩⟩
  have hbd := ht S hSn 2 (Nat.le_refl 2)
    ⟨fun idx => if idx.val = 0 then a else b,
     fun idx => by by_cases h : idx.val = 0 <;> simp [h, hmemS, a, b] <;> omega,
     fun idx jdx hij hr => by
       by_cases hi : idx.val = 0
       · have hj : jdx.val ≠ 0 := fun h => hij (Fin.ext (by omega))
         simp only [hi, hj, ↓reduceIte] at hr; exact hno hr
       · have hj : jdx.val = 0 := by omega
         simp only [hi, hj, ↓reduceIte] at hr; exact hno (hr.rev hsd)⟩
  omega

private theorem Gsharp_critical_clique_A {k : Nat} (hk : 4 ≤ k)
    {u v : Fin (2 * sideLen k)} (hu : u.val < sideLen k) (hv : v.val < sideLen k) (hne : u ≠ v) :
    ¬ Tough (deleteEdge (Gsharp k) u v) k 2 := by
  have ⟨_, hlt, h5, h2ns, _⟩ := sideLen_props hk
  let ns := sideLen k
  let S : List (Fin (2 * ns)) := (List.finRange (2 * ns)).filter (fun w =>
    decide ((w.val < ns ∧ w ≠ u ∧ w ≠ v) ∨ (u.val < k ∧ w.val = u.val + ns) ∨ (v.val < k ∧ w.val = v.val + ns)))
  have hSn : S.Nodup := (List.nodup_finRange _).filter _
  have hmemS : ∀ w : Fin (2 * ns), w ∈ S ↔
      (w.val < ns ∧ w ≠ u ∧ w ≠ v) ∨ (u.val < k ∧ w.val = u.val + ns) ∨ (v.val < k ∧ w.val = v.val + ns) :=
    fun w => by simp [S, List.mem_finRange]
  have hSlen_le : S.length ≤ ns := by
    let Arest := (List.finRange (2 * ns)).filter (fun w => decide (w.val < ns ∧ w ≠ u ∧ w ≠ v))
    let extra : List (Fin (2 * ns)) :=
      (if h : u.val < k then [⟨u.val + ns, by omega⟩] else []) ++
      (if h : v.val < k then [⟨v.val + ns, by omega⟩] else [])
    have hArest_len : Arest.length = ns - 2 := by
      let allA := (List.finRange ns).map (fun i => (⟨i.val, by omega⟩ : Fin (2 * ns)))
      have hall_nd : allA.Nodup := nodup_map_inj (List.nodup_finRange ns) (fun x y h => Fin.ext (by simpa using congrArg Fin.val h))
      have hum : u ∈ allA := List.mem_map.mpr ⟨⟨u.val, hu⟩, List.mem_finRange _, rfl⟩
      have hvm : v ∈ allA.erase u := (List.mem_erase_of_ne hne.symm).mpr (List.mem_map.mpr ⟨⟨v.val, hv⟩, List.mem_finRange _, rfl⟩)
      have heq := nodup_len_eq_of_iff ((List.nodup_finRange (2 * ns)).filter (fun w => decide (w.val < ns ∧ w ≠ u ∧ w ≠ v))) ((hall_nd.erase u).erase v) (fun w => by
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · rintro ⟨hw, hnu, hnv⟩
          exact (List.mem_erase_of_ne hnv).mpr ((List.mem_erase_of_ne hnu).mpr (List.mem_map.mpr ⟨⟨w.val, hw⟩, List.mem_finRange _, rfl⟩))
        · intro hw
          have hnv : w ≠ v := fun e => by subst e; exact List.Nodup.not_mem_erase (hall_nd.erase u) hw
          have hw' := List.mem_of_mem_erase hw
          have hnu : w ≠ u := fun e => by subst e; exact List.Nodup.not_mem_erase hall_nd hw'
          rcases List.mem_map.mp (List.mem_of_mem_erase hw') with ⟨i, _, rfl⟩
          exact ⟨i.isLt, hnu, hnv⟩)
      rw [List.length_erase_of_mem hvm, List.length_erase_of_mem hum, List.length_map, List.length_finRange] at heq
      change Arest.length = ns - 2
      omega
    have hextra_le : extra.length ≤ 2 := by unfold extra; rw [List.length_append]; split <;> split <;> simp
    have hle := nodup_len_le_of_subset (ys := Arest ++ extra) hSn (fun w hw => by
      rcases (hmemS w).mp hw with h1 | ⟨huk, hw1⟩ | ⟨hvk, hw2⟩
      · exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h1⟩))
      · refine List.mem_append.mpr (.inr (List.mem_append.mpr (.inl ?_)))
        simp only [huk, ↓reduceDIte, List.mem_singleton]; exact Fin.ext hw1
      · refine List.mem_append.mpr (.inr (List.mem_append.mpr (.inr ?_)))
        simp only [hvk, ↓reduceDIte, List.mem_singleton]; exact Fin.ext hw2)
    rw [List.length_append] at hle; omega
  -- Pick a vertex b in B \ S (exists since |B| = ns >= 5 and at most 2 of B are in S)
  have hex_b : ∃ b : Fin (2 * ns), ns ≤ b.val ∧ b ∉ S := by
    let b0 : Fin (2 * ns) := ⟨ns, by omega⟩
    let b1 : Fin (2 * ns) := ⟨ns + 1, by omega⟩
    let b2 : Fin (2 * ns) := ⟨ns + 2, by omega⟩
    have hpick : ∀ x : Fin (2 * ns), ns ≤ x.val → x ∈ S → x.val = u.val + ns ∨ x.val = v.val + ns := fun x hx hS => by
      rcases (hmemS x).mp hS with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · omega
      · exact .inl h2
      · exact .inr h2
    by_cases h0 : b0 ∈ S
    · by_cases h1 : b1 ∈ S
      · by_cases h2 : b2 ∈ S
        · rcases hpick b0 (by dsimp [b0]; omega) h0 with e0 | e0 <;>
          rcases hpick b1 (by dsimp [b1]; omega) h1 with e1 | e1 <;>
          rcases hpick b2 (by dsimp [b2]; omega) h2 with e2 | e2 <;>
          dsimp [b0, b1, b2] at e0 e1 e2 <;> omega
        · exact ⟨b2, by dsimp [b2]; omega, h2⟩
      · exact ⟨b1, by dsimp [b1]; omega, h1⟩
    · exact ⟨b0, by dsimp [b0]; omega, h0⟩
  obtain ⟨b, hb_ge, hbS⟩ := hex_b
  have hiso : ∀ {x y : Fin (2 * ns)} (a : Fin (2 * ns)), (a = u ∨ a = v) →
      Reach (deleteEdge (Gsharp k) u v) S x y → x = a → y = a := by
    intro x y a ha hr; induction hr with
    | refl _ => exact id
    | @step w z _ he hz ih =>
      obtain ⟨⟨hwz, he'⟩, hnd⟩ := he
      intro hx; have hwa := ih hx; subst hwa
      exfalso
      rcases ha with rfl | rfl
      · rcases he' with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
        · by_cases hzv : z = v
          · exact hnd (.inl ⟨rfl, hzv⟩)
          · exact hz ((hmemS z).mpr (.inl ⟨h2, hwz.symm, hzv⟩))
        · omega
        · exact hz ((hmemS z).mpr (.inr (.inl ⟨h1, h2⟩)))
        · omega
      · rcases he' with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
        · by_cases hzu : z = u
          · exact hnd (.inr ⟨rfl, hzu⟩)
          · exact hz ((hmemS z).mpr (.inl ⟨h2, hzu, hwz.symm⟩))
        · omega
        · exact hz ((hmemS z).mpr (.inr (.inr ⟨h1, h2⟩)))
        · omega
  let r : Fin 3 → Fin (2 * ns) := fun i =>
    if i.val = 0 then u else if i.val = 1 then v else b
  have hsd : Simple (deleteEdge (Gsharp k) u v) :=
    ⟨fun w h => (Gsharp_simple k).1 w h.1, fun x y h => ⟨(Gsharp_simple k).2 x y h.1, fun d => h.2 (d.elim (fun z => .inr ⟨z.2, z.1⟩) (fun z => .inl ⟨z.2, z.1⟩))⟩⟩
  have ha3 : AtLeast (deleteEdge (Gsharp k) u v) S 3 :=
    ⟨r, fun i => by
        match i with
        | ⟨0, _⟩ => dsimp [r]; intro h; rcases (hmemS u).mp h with ⟨_, hne1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩; exact hne1 rfl; omega; omega
        | ⟨1, _⟩ => dsimp [r]; intro h; rcases (hmemS v).mp h with ⟨_, _, hne2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩; exact hne2 rfl; omega; omega
        | ⟨2, _⟩ => dsimp [r]; exact hbS,
     fun i j hij hr => by
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact hij rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact hne (hiso u (.inl rfl) hr rfl).symm
        | ⟨0, _⟩, ⟨2, _⟩ => have := hiso u (.inl rfl) hr rfl; dsimp [r] at this; subst this; omega
        | ⟨1, _⟩, ⟨0, _⟩ => exact hne (hiso v (.inr rfl) hr rfl)
        | ⟨1, _⟩, ⟨1, _⟩ => exact hij rfl
        | ⟨1, _⟩, ⟨2, _⟩ => have := hiso v (.inr rfl) hr rfl; dsimp [r] at this; subst this; omega
        | ⟨2, _⟩, ⟨0, _⟩ => have := hiso u (.inl rfl) (hr.rev hsd) rfl; dsimp [r] at this; subst this; omega
        | ⟨2, _⟩, ⟨1, _⟩ => have := hiso v (.inr rfl) (hr.rev hsd) rfl; dsimp [r] at this; subst this; omega
        | ⟨2, _⟩, ⟨2, _⟩ => exact hij rfl⟩
  intro ht
  have hbd := ht S hSn 3 (by omega) ha3
  omega

private def swapSide {k : Nat} (v : Fin (2 * sideLen k)) : Fin (2 * sideLen k) :=
  let ns := sideLen k
  if h : v.val < ns then ⟨v.val + ns, by omega⟩ else ⟨v.val - ns, by omega⟩

private theorem swapSide_invol {k : Nat} (v : Fin (2 * sideLen k)) : swapSide (swapSide v) = v := by
  unfold swapSide; apply Fin.ext
  by_cases h : v.val < sideLen k
  · rw [dite_eq_left h]; dsimp; rw [dite_eq_right (by omega)]; dsimp; omega
  · rw [dite_eq_right h]; dsimp; rw [dite_eq_left (by omega)]; dsimp; omega

private theorem swapSide_adj {k : Nat} (u v : Fin (2 * sideLen k)) :
    Gsharp k (swapSide u) (swapSide v) ↔ Gsharp k u v := by
  have hne_iff : swapSide u ≠ swapSide v ↔ u ≠ v :=
    ⟨fun h e => h (congrArg swapSide e), fun h e => h (by have := congrArg swapSide e; simpa [swapSide_invol] using this)⟩
  unfold Gsharp; rw [hne_iff]; unfold swapSide
  by_cases hu : u.val < sideLen k <;> by_cases hv : v.val < sideLen k <;> simp [hu, hv] <;> omega

theorem Gsharp_minimally_tough {k : Nat} (hk : 4 ≤ k) :
    MinimallyTough (Gsharp k) k 2 := by
  have ⟨_, hlt, _, _, _⟩ := sideLen_props hk
  let ns := sideLen k
  refine ⟨Gsharp_noncomplete hk, Gsharp_tough hk, Gsharp_attained hk, ?_⟩
  intro u v ⟨hne, he⟩
  rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact Gsharp_critical_clique_A hk hu hv hne
  · -- Symmetrically map through swapSide involution
    intro ht
    have hsu : (swapSide u).val < ns := by unfold swapSide; rw [dite_eq_right (show ¬ u.val < ns by omega)]; dsimp; omega
    have hsv : (swapSide v).val < ns := by unfold swapSide; rw [dite_eq_right (show ¬ v.val < ns by omega)]; dsimp; omega
    have hsne : swapSide u ≠ swapSide v := fun e => hne (by have := congrArg swapSide e; simpa [swapSide_invol] using this)
    apply Gsharp_critical_clique_A hk hsu hsv hsne
    intro X hXn c hc2 ⟨r, hr, hsep⟩
    have hmap : ∀ {a b : Fin (2 * ns)},
        Reach (deleteEdge (Gsharp k) u v) (X.map swapSide) a b →
        Reach (deleteEdge (Gsharp k) (swapSide u) (swapSide v)) X (swapSide a) (swapSide b) := by
      intro a b hrr; induction hrr with
      | refl hm => exact .refl (fun hx => hm (List.mem_map.mpr ⟨_, hx, swapSide_invol _⟩))
      | @step w z _ he hz ih =>
        obtain ⟨ha, hnd⟩ := he
        refine .step ih ⟨(swapSide_adj w z).mpr ha, fun d => hnd ?_⟩
          (fun hx => hz (List.mem_map.mpr ⟨_, hx, swapSide_invol _⟩))
        rcases d with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨by have := congrArg swapSide h1; simpa [swapSide_invol] using this,
                      by have := congrArg swapSide h2; simpa [swapSide_invol] using this⟩
        · exact .inr ⟨by have := congrArg swapSide h1; simpa [swapSide_invol] using this,
                      by have := congrArg swapSide h2; simpa [swapSide_invol] using this⟩
    have hXn' : (X.map swapSide).Nodup := nodup_map_inj hXn (fun x y e => by have := congrArg swapSide e; simpa [swapSide_invol] using this)
    have hbd := ht (X.map swapSide) hXn' c hc2
      ⟨fun i => swapSide (r i),
       fun i hm => by
         rcases List.mem_map.mp hm with ⟨x, hx, e⟩
         have hx' : x = r i := by have := congrArg swapSide e; simpa [swapSide_invol] using this
         exact hr i (hx' ▸ hx),
       fun i j hij hrr => hsep i j hij (by simpa [swapSide_invol] using hmap hrr)⟩
    simpa [List.length_map] using hbd
  · have hv_eq : v = ⟨u.val + ns, by omega⟩ := Fin.ext hv
    have heq_t : deleteEdge (Gsharp k) u v = deleteEdge (Gsharp k) ⟨u.val, by omega⟩ ⟨u.val + ns, by omega⟩ := by
      have : u = ⟨u.val, by omega⟩ := rfl
      exact (congrArg (fun x => deleteEdge (Gsharp k) x v) this).trans
        (congrArg (fun y => deleteEdge (Gsharp k) ⟨u.val, by omega⟩ y) hv_eq)
    rw [heq_t]
    exact Gsharp_critical_match hk (i := ⟨u.val, hu⟩)
  · intro ht
    apply Gsharp_critical_match hk (i := ⟨v.val, hv⟩)
    have hsym : ∀ a b, deleteEdge (Gsharp k) u v a b ↔
        deleteEdge (Gsharp k) ⟨v.val, by omega⟩ ⟨v.val + ns, by omega⟩ a b := fun a b => by
      have hu' : u = ⟨v.val + ns, by omega⟩ := Fin.ext hu
      have heq_t : deleteEdge (Gsharp k) u v = deleteEdge (Gsharp k) ⟨v.val + ns, by omega⟩ ⟨v.val, by omega⟩ :=
        congrArg (fun x => deleteEdge (Gsharp k) x v) hu'
      rw [heq_t]
      exact ⟨fun ⟨h, d⟩ => ⟨h, fun d' => d (d'.elim Or.inr Or.inl)⟩,
             fun ⟨h, d⟩ => ⟨h, fun d' => d (d'.elim Or.inr Or.inl)⟩⟩
    intro X hXn c hc2 ha
    exact ht X hXn c hc2 (ha.mono_graph (fun a b h => (hsym a b).mp h))

/-- Sharpness theorem: for every integer `k >= 4` (half-integer toughness `t = k/2 >= 2`),
    there exists a finite, simple, connected, noncomplete, claw-free, minimally `(k/2)`-tough
    graph on `2*(k + (k-1)/2)` vertices achieving minimum degree `ceil(3k/2) - 2`. -/
theorem sharpness_half_integers (k : Nat) (hk : 4 ≤ k) :
    let n := 2 * (k + (k - 1) / 2)
    ∃ G : Rel n,
      Simple G ∧ Connected G ∧ Noncomplete G ∧ IsClawFree G ∧
      MinimallyTough G k 2 ∧
      minDeg G = (3 * k + 1) / 2 - 2 :=
  ⟨Gsharp k, Gsharp_simple k, Gsharp_connected hk, Gsharp_noncomplete hk,
    Gsharp_clawfree k, Gsharp_minimally_tough hk, Gsharp_minDeg hk⟩

end ClawFree
