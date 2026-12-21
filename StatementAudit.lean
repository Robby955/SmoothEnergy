import SmoothEnergy

/-! Restate the square-logarithm estimate and extract a concrete strict improvement. -/
set_option autoImplicit false
open Finset Filter
open scoped Classical
namespace StatementAudit

theorem log_squared (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let S := (Icc 1 ⌊X⌋₊).filter fun n =>
        ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ (Real.log X)^2
      (#{z ∈ S ×ˢ S ×ˢ S ×ˢ S | z.1 + z.2.1 = z.2.2.1 + z.2.2.2} : ℝ) ≤
        (S.card : ℝ)^3 * X^(ε - 3/46) :=
  SmoothEnergy.Tree.Rise.square_log h

theorem thirteen_over_two_hundred :
    ∀ᶠ X : ℝ in atTop,
      let S := (Icc 1 ⌊X⌋₊).filter fun n =>
        ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ (Real.log X)^2
      (∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, if a+b = c+d then (1:ℝ) else 0) ≤
        (S.card : ℝ)^3 * X^(-(13/200:ℝ)) := by
  filter_upwards [log_squared (1/4600) (by norm_num)] with X h
  have hcount {ι : Type} (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
      ((S.filter P).card:ℝ) = ∑ i ∈ S, if P i then (1:ℝ) else 0 := by simp
  dsimp only at h
  rw [hcount, show (1/4600:ℝ)-3/46= -(13/200:ℝ) by norm_num] at h
  simp only [sum_product] at h
  exact h

theorem gain : (1/16:ℝ) < 13/200 ∧ (13/200:ℝ) < 3/46 ∧ (3/46:ℝ)-1/16 = 1/368 := by
  norm_num

#print axioms log_squared
#print axioms thirteen_over_two_hundred
#print axioms gain
#check log_squared
#check thirteen_over_two_hundred
end StatementAudit
