module
public import ClawFree.UpperBound
public import ClawFree.Sharpness

/-! Independent audit unfolding all definitions down to primitives, checking
    non-vacuity on `G_4`, `G_5`, `G_16`, and printing axioms for every theorem. -/
@[expose] public section
namespace AuditClawFree

/-- Main theorem unfolded down to primitive graph, reachability, toughness,
    and minimum-degree definitions. -/
theorem audit_main_bounds_unfolded {n : Nat} (G : Fin n → Fin n → Prop)
    (hirr : ∀ v, ¬ G v v)
    (hsym : ∀ u v, G u v → G v u)
    (hpos : 0 < n)
    (hconn : ∀ u v, ClawFree.Reach G [] u v)
    (hcf : ∀ v a b c, a ≠ b → a ≠ c → b ≠ c → G v a → G v b → G v c →
      G a b ∨ G a c ∨ G b c)
    (hnc : ∃ a b, a ≠ b ∧ ¬ G a b)
    {p q : Nat} (hq : 0 < q) (hge2 : 2 * q ≤ p)
    (ht : ∀ S : List (Fin n), S.Nodup → ∀ c : Nat, 2 ≤ c →
      (∃ r : Fin c → Fin n, (∀ i, r i ∉ S) ∧
        (∀ i j, i ≠ j → ¬ ClawFree.Reach G S (r i) (r j))) →
      p * c ≤ q * S.length)
    (hat : ∃ S : List (Fin n), S.Nodup ∧ ∃ c : Nat, 2 ≤ c ∧
      (∃ r : Fin c → Fin n, (∀ i, r i ∉ S) ∧
        (∀ i j, i ≠ j → ¬ ClawFree.Reach G S (r i) (r j))) ∧
      p * c = q * S.length)
    (hcrit : ∀ u v, G u v → ¬ ∀ S : List (Fin n), S.Nodup → ∀ c : Nat, 2 ≤ c →
      (∃ r : Fin c → Fin n, (∀ i, r i ∉ S) ∧
        (∀ i j, i ≠ j → ¬ ClawFree.Reach (ClawFree.deleteEdge G u v) S (r i) (r j))) →
      p * c ≤ q * S.length) :
    (∃ k : Nat, 4 ≤ k ∧ k * q = 2 * p) ∧
    2 * p ≤ q * ClawFree.minDeg G ∧
    ClawFree.minDeg G ≤ (3 * p + q - 1) / q - 2 :=
  ClawFree.clawfree_min_tough_degree_bounds G ⟨hirr, hsym⟩ ⟨hpos, hconn⟩ hcf
    hq hge2 ⟨hnc, ht, hat, hcrit⟩

theorem audit_t2_exact_4 {n : Nat} (G : Fin n → Fin n → Prop)
    (hs : ClawFree.Simple G) (hconn : ClawFree.Connected G) (hcf : ClawFree.IsClawFree G)
    (hmt : ClawFree.MinimallyTough G 2 1) : ClawFree.minDeg G = 4 :=
  ClawFree.clawfree_min_tough_two_exact G hs hconn hcf hmt

theorem audit_t8_le_22 {n : Nat} (G : Fin n → Fin n → Prop)
    (hs : ClawFree.Simple G) (hconn : ClawFree.Connected G) (hcf : ClawFree.IsClawFree G)
    (hmt : ClawFree.MinimallyTough G 8 1) : ClawFree.minDeg G ≤ 22 :=
  ClawFree.clawfree_min_tough_eight_le_22 G hs hconn hcf hmt

theorem audit_sharpness_unfolded (k : Nat) (hk : 4 ≤ k) :
    let n := 2 * (k + (k - 1) / 2)
    ∃ G : Fin n → Fin n → Prop,
      (∀ v, ¬ G v v) ∧ (∀ u v, G u v → G v u) ∧
      (0 < n ∧ ∀ u v, ClawFree.Reach G [] u v) ∧
      (∃ a b, a ≠ b ∧ ¬ G a b) ∧
      (∀ v a b c, a ≠ b → a ≠ c → b ≠ c → G v a → G v b → G v c →
        G a b ∨ G a c ∨ G b c) ∧
      ClawFree.MinimallyTough G k 2 ∧
      ClawFree.minDeg G = (3 * k + 1) / 2 - 2 := by
  obtain ⟨G, hs, hc, hnc, hcf, hmt, hmd⟩ := ClawFree.sharpness_half_integers k hk
  exact ⟨G, hs.1, hs.2, hc, hnc, hcf, hmt, hmd⟩

/-- Non-vacuity check: `G_4` has `10` vertices, toughness `4/2 = 2`, minDeg `4`. -/
theorem audit_G4_params :
    2 * ClawFree.sideLen 4 = 10 ∧
    ClawFree.Simple (ClawFree.Gsharp 4) ∧
    ClawFree.Connected (ClawFree.Gsharp 4) ∧
    ClawFree.IsClawFree (ClawFree.Gsharp 4) ∧
    ClawFree.MinimallyTough (ClawFree.Gsharp 4) 4 2 ∧
    ClawFree.minDeg (ClawFree.Gsharp 4) = 4 :=
  ⟨rfl, ClawFree.Gsharp_simple 4, ClawFree.Gsharp_connected (by omega),
    ClawFree.Gsharp_clawfree 4, ClawFree.Gsharp_minimally_tough (by omega),
    ClawFree.Gsharp_minDeg (by omega)⟩

/-- Non-vacuity check: `G_5` has `14` vertices, toughness `5/2`, minDeg `6`. -/
theorem audit_G5_params :
    2 * ClawFree.sideLen 5 = 14 ∧
    ClawFree.MinimallyTough (ClawFree.Gsharp 5) 5 2 ∧
    ClawFree.minDeg (ClawFree.Gsharp 5) = 6 :=
  ⟨rfl, ClawFree.Gsharp_minimally_tough (by omega), ClawFree.Gsharp_minDeg (by omega)⟩

/-- Non-vacuity check: `G_16` has `46` vertices, toughness `16/2 = 8`, minDeg `22`. -/
theorem audit_G16_params :
    2 * ClawFree.sideLen 16 = 46 ∧
    ClawFree.MinimallyTough (ClawFree.Gsharp 16) 16 2 ∧
    ClawFree.minDeg (ClawFree.Gsharp 16) = 22 :=
  ⟨rfl, ClawFree.Gsharp_minimally_tough (by omega), ClawFree.Gsharp_minDeg (by omega)⟩

end AuditClawFree

#print axioms ClawFree.clawfree_min_tough_degree_bounds
#print axioms ClawFree.clawfree_min_tough_two_exact
#print axioms ClawFree.clawfree_min_tough_eight_le_22
#print axioms ClawFree.sharpness_half_integers
#print axioms AuditClawFree.audit_main_bounds_unfolded
#print axioms AuditClawFree.audit_t2_exact_4
#print axioms AuditClawFree.audit_t8_le_22
#print axioms AuditClawFree.audit_sharpness_unfolded
#print axioms AuditClawFree.audit_G4_params
#print axioms AuditClawFree.audit_G5_params
#print axioms AuditClawFree.audit_G16_params
