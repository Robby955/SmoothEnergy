import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Sublists
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.CharP.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Retaining the smooth cofactor in a residue-class count at the square-logarithm cutoff.
The final theorems are SmoothEnergy.Tree.Rise.mathlib_square_log and
SmoothEnergy.Tree.Rise.square_log. The only imports are from Mathlib.

Author: Rob Sneiderman. See the manuscript for the proof and attribution. -/

/-! Subprojections and their normalized sum. -/

set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset

def residues (H : Finset ℕ) (p : ℕ) : Finset ℕ := H.image (· % p)

def fiber (H : Finset ℕ) (p r : ℕ) : Finset ℕ := H.filter (fun x => x % p = r)

theorem fiber_nonempty {H : Finset ℕ} {p r : ℕ} (hr : r ∈ residues H p) :
    (fiber H p r).Nonempty := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hr
  exact ⟨x, mem_filter.mpr ⟨hx,he⟩⟩

theorem residues_nonempty {H : Finset ℕ} (hH : H.Nonempty) (p : ℕ) :
    (residues H p).Nonempty := hH.image _

theorem residues_card_le (H : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (residues H p).card ≤ p := by
  have hs : residues H p ⊆ range p := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ hp)
  exact (card_le_card hs).trans (card_range p).le

theorem sum_residues_fiber_le (H : Finset ℕ) (p l : ℕ) :
    (∑ r ∈ residues H p, (residues (fiber H p r) l).card) ≤ (residues H (p * l)).card := by
  let K := residues H (p * l)
  have h (r : ℕ) : residues (fiber H p r) l ⊆ residues (fiber K p r) l := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hx',hr⟩ := mem_filter.mp hx
    refine mem_image.mpr ⟨x % (p * l),mem_filter.mpr ⟨mem_image_of_mem _ hx',?_⟩,?_⟩
    · exact (Nat.mod_mod_of_dvd x (dvd_mul_right p l)).trans hr
    · exact Nat.mod_mod_of_dvd x (dvd_mul_left l p)
  calc
    _ ≤ ∑ r ∈ residues H p, (fiber K p r).card :=
      sum_le_sum fun r _ => (card_le_card (h r)).trans card_image_le
    _ = (K.filter (fun x => x % p ∈ residues H p)).card :=
      sum_card_fiberwise_eq_card_filter K (residues H p) (· % p)
    _ ≤ K.card := card_filter_le _ _

noncomputable section

private def projection (M : ℕ → ℝ) (H : Finset ℕ) (s : List ℕ) : ℝ :=
  ((residues H s.prod).card : ℝ) / (s.map M).prod

/-- Sum of normalized projection sizes, with one term per sublist. -/
def capacity (M : ℕ → ℝ) (H : Finset ℕ) (ps : List ℕ) : ℝ :=
  (ps.sublists'.map (projection M H)).sum

variable {M : ℕ → ℝ} {H : Finset ℕ} {ps : List ℕ} {p r : ℕ}

private theorem norm_pos (hM : ∀ p, 0 < M p) (s : List ℕ) : 0 < (s.map M).prod := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_pos (hM p) ih

private theorem projection_nonneg (hM : ∀ p, 0 < M p) (s : List ℕ) :
    0 ≤ projection M H s := div_nonneg (Nat.cast_nonneg _) (norm_pos hM s).le

private theorem projection_sum_nonneg (hM : ∀ p, 0 < M p) (ss : List (List ℕ)) :
    0 ≤ (ss.map (projection M H)).sum := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
  exact projection_nonneg hM s

theorem capacity_nonneg (hM : ∀ p, 0 < M p) : 0 ≤ capacity M H ps :=
  projection_sum_nonneg hM _

theorem one_le_capacity_nil (M : ℕ → ℝ) (hH : H.Nonempty) : 1 ≤ capacity M H [] := by
  have hc : 1 ≤ (residues H 1).card := card_pos.mpr (residues_nonempty hH 1)
  simpa [capacity,projection] using (Nat.cast_le (α := ℝ)).mpr hc

theorem capacity_cons (M : ℕ → ℝ) (H : Finset ℕ) (p : ℕ) (ps : List ℕ) :
    capacity M H (p :: ps) = capacity M H ps +
      ((ps.sublists'.map (List.cons p)).map (projection M H)).sum := by
  rw [capacity,List.sublists'_cons,List.map_append,List.sum_append]
  rfl

theorem capacity_child_le (hM : ∀ p, 0 < M p) :
    capacity M (fiber H p r) ps ≤ capacity M H (p :: ps) := by
  rw [capacity_cons]
  refine le_add_of_le_of_nonneg ?_ (projection_sum_nonneg hM _)
  apply List.sum_le_sum
  intro s _
  apply div_le_div_of_nonneg_right _ (norm_pos hM s).le
  exact Nat.cast_le.mpr (card_le_card (image_subset_image (filter_subset _ _)))

private theorem sum_projection_child_le (hM : ∀ p, 0 < M p) (s : List ℕ) :
    (∑ r ∈ residues H p, projection M (fiber H p r) s) ≤ M p * projection M H (p :: s) := by
  have hs := Nat.cast_le (α := ℝ) |>.mpr (sum_residues_fiber_le H p s.prod)
  rw [Nat.cast_sum] at hs
  simp only [projection,List.prod_cons,List.map_cons,← sum_div]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (hM p).ne']
  exact div_le_div_of_nonneg_right hs (norm_pos hM s).le

private theorem sum_capacity_aux (hM : ∀ p, 0 < M p) (ss : List (List ℕ)) :
    (∑ r ∈ residues H p, (ss.map (projection M (fiber H p r))).sum) ≤
      M p * ((ss.map (List.cons p)).map (projection M H)).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,mul_add]
    exact add_le_add (sum_projection_child_le hM s) ih

theorem sum_capacity_child_le (hM : ∀ p, 0 < M p) :
    (∑ r ∈ residues H p, capacity M (fiber H p r) ps) ≤ M p * capacity M H (p :: ps) := by
  rw [capacity_cons]
  exact (sum_capacity_aux hM ps.sublists').trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (capacity_nonneg hM)) (hM p).le)

theorem capacity_le {L : ℝ} (hM : ∀ p, 0 < M p)
    (h : ∀ s : List ℕ, s.Sublist ps → ((residues H s.prod).card : ℝ) ≤ L * (s.map M).prod) :
    capacity M H ps ≤ 2 ^ ps.length * L := by
  apply (List.sum_le_length_nsmul (ps.sublists'.map (projection M H)) L ?_).trans
  · simp [nsmul_eq_mul]
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    exact (div_le_iff₀ (norm_pos hM s)).mpr (h s (List.mem_sublists'.mp hs))

end
end SmoothEnergy.Tree

/-! Tensorization of prime-level affine incidences in terms of all subprojections. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset
open scoped Classical
noncomputable section

def line (p i j k l : ℕ) : ℝ := if i*j+k ≡ l [MOD p] then 1 else 0

def solutions (A B C D : Finset ℕ) (ps : List ℕ) :=
  (A ×ˢ B ×ˢ C ×ˢ D).filter fun t =>
    ∀ p ∈ ps, t.1*t.2.1 + t.2.2.1 ≡ t.2.2.2 [MOD p]

def Bounded (H : Finset ℕ) (ps : List ℕ) (F : ℝ) : Prop :=
  ∀ x ∈ H, ((H.filter fun y => ∀ p ∈ ps, y % p = x % p).card : ℝ) ≤ F

variable {H A B C D : Finset ℕ} {p i : ℕ} {ps : List ℕ} {F : ℝ}

theorem Bounded.child (h : Bounded H (p :: ps) F) (i : ℕ) :
    Bounded (fiber H p i) ps F := by
  intro x hx
  obtain ⟨hx,hxi⟩ := mem_filter.mp hx
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h x hx)
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  obtain ⟨hy,hyi⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,by simpa only [List.forall_mem_cons] using (And.intro (hyi.trans hxi.symm) he)⟩

theorem step_count (A B C D : Finset ℕ) (p : ℕ) (ps : List ℕ) :
    ((solutions A B C D (p :: ps)).card : ℝ) ≤
    ∑ i ∈ residues A p, ∑ j ∈ residues B p, ∑ k ∈ residues C p, ∑ l ∈ residues D p,
      ((solutions (fiber A p i) (fiber B p j) (fiber C p k) (fiber D p l) ps).card : ℝ)
        * line p i j k l := by
  let R := residues A p ×ˢ residues B p ×ˢ residues C p ×ˢ residues D p
  let G := fun t : ℕ × ℕ × ℕ × ℕ => if t.1*t.2.1+t.2.2.1 ≡ t.2.2.2 [MOD p] then
    solutions (fiber A p t.1) (fiber B p t.2.1) (fiber C p t.2.2.1)
      (fiber D p t.2.2.2) ps else ∅
  have sub : solutions A B C D (p :: ps) ⊆ R.biUnion G := by
    rintro ⟨a,b,c,d⟩ ht
    simp only [solutions,mem_filter,mem_product,List.forall_mem_cons] at ht
    obtain ⟨⟨ha,hb,hc,hd⟩,he,hs⟩ := ht
    refine mem_biUnion.mpr ⟨(a%p,b%p,c%p,d%p), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_product.mpr
        ⟨mem_image_of_mem _ hb,mem_product.mpr ⟨mem_image_of_mem _ hc,mem_image_of_mem _ hd⟩⟩⟩
    have hm : a%p * (b%p) + c%p ≡ d%p [MOD p] := by
      have hn (x : ℕ) : x%p ≡ x [MOD p] := Nat.mod_mod _ _
      exact ((((hn a).mul (hn b)).add (hn c)).trans he).trans (hn d).symm
    simp only [G,ite_eq_left hm,solutions,mem_filter,mem_product,fiber,ha,hb,hc,hd,and_self]
    exact ⟨trivial,hs⟩
  have ht := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at ht
  refine ht.trans (le_of_eq ?_)
  simp only [R,sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => ?_
  by_cases h : i*j+k ≡ l [MOD p] <;> simp [G,line,h]
end
end SmoothEnergy.Tree

/-! Counting occupied residue classes. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset

/-- The class of x modulo l contains at least F elements of H. -/
def heavy (H : Finset ℕ) (l : ℕ) (F : ℝ) (x : ℕ) : Prop :=
  F ≤ ((fiber H l (x % l)).card : ℝ)

theorem heavy_card_le {S H : Finset ℕ} {l : ℕ} {F : ℝ} (hF : 0 < F)
    (h : ∀ x ∈ S, heavy H l F x) : ((residues S l).card : ℝ) ≤ H.card / F := by
  apply (le_div_iff₀ hF).mpr
  calc
    _ = ∑ _r ∈ residues S l, F := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ r ∈ residues S l, ((fiber H l r).card : ℝ) := by
      refine sum_le_sum ?_
      intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      exact h x hx
    _ ≤ (H.card : ℝ) := by
      rw [← Nat.cast_sum]
      apply Nat.cast_le.mpr
      unfold fiber
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _

end SmoothEnergy.Tree

/-! Selecting divisors and counting residue classes. -/

set_option autoImplicit false
namespace SmoothEnergy
open Finset

open scoped Classical in
/-- Positive integers up to X with every prime divisor at most y. -/
noncomputable def sm (X y : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun n => ∀ p : ℕ, p.Prime → p ∣ n → p ≤ y)

theorem mem_sm {X y n : ℕ} :
    n ∈ sm X y ↔ (1 ≤ n ∧ n ≤ X) ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ y := by
  classical
  rw [sm, mem_filter, mem_Icc]

theorem mem_sm_of_dvd {X y n m Z : ℕ} (hn : n ∈ sm X y) (hm : m ∣ n) (hz : m ≤ Z) :
    m ∈ sm Z y := by
  obtain ⟨⟨hn₀, _⟩, hs⟩ := mem_sm.mp hn
  exact mem_sm.mpr ⟨⟨Nat.pos_of_dvd_of_pos hm hn₀, hz⟩, fun p hp hd => hs p hp (hd.trans hm)⟩

/-- The largest divisor at most U can only stop short of n if multiplying it
by a remaining prime factor would exceed U. -/
private theorem exists_large_divisor {X y n U : ℕ} (hn : n ∈ sm X y) (hU : 0 < U) :
    ∃ u ∈ Icc 1 U, u ∣ n ∧ (u = n ∨ U < u * y) := by
  let u := Nat.findGreatest (fun d => d ∣ n) U
  have hu : 1 ≤ u := Nat.le_findGreatest (P := fun d => d ∣ n) hU (one_dvd n)
  have hd : u ∣ n := Nat.findGreatest_spec (P := fun d => d ∣ n) hU (one_dvd n)
  refine ⟨u, mem_Icc.mpr ⟨hu, Nat.findGreatest_le _⟩, hd, ?_⟩
  apply or_iff_not_imp_left.mpr
  intro hne
  obtain ⟨v, hv⟩ := hd
  have hv₁ : v ≠ 1 := by
    intro h
    rw [h, Nat.mul_one] at hv
    exact hne hv.symm
  obtain ⟨p, hp, hpv⟩ := Nat.exists_prime_and_dvd hv₁
  have hpd : u * p ∣ n := hv.symm ▸ Nat.mul_dvd_mul_left u hpv
  have hpy := (mem_sm.mp hn).2 p hp ((dvd_mul_left p u).trans hpd)
  have hlt : u < u * p := by
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (show 0 < u from hu)
  have hgt : U < u * p :=
    lt_of_not_ge fun he => hlt.not_ge (Nat.le_findGreatest (P := fun d => d ∣ n) he hpd)
  exact hgt.trans_le (Nat.mul_le_mul_left u hpy)

/-- A smooth n at least Q has a smooth divisor in the interval [Q, Q*y]. -/
theorem exists_smooth_divisor {X y n Q : ℕ} (hn : n ∈ sm X y) (hQ : 0 < Q)
    (hQn : Q ≤ n) (hy : 0 < y) :
    ∃ q ∈ sm (Q * y) y, Q ≤ q ∧ q ∣ n := by
  obtain ⟨q, hq, hd, he⟩ := exists_large_divisor hn (Nat.mul_pos hQ hy)
  refine ⟨q, mem_sm_of_dvd hn hd (mem_Icc.mp hq).2, ?_, hd⟩
  rcases he with rfl | h
  · exact hQn
  · exact Nat.le_of_mul_le_mul_right h.le hy

/-- For n > l remove the common gcd, then select a divisor at most the
reduced modulus. The complementary factor v is a unit modulo that modulus. -/
private theorem exists_residue_factor {X y n l r : ℕ} (hn : n ∈ sm X y)
    (hr : n ≡ r [MOD l]) (hl : 0 < l) (hln : l < n) :
    ∃ v : ↥(sm (X * y / l) y), ∃ u ∈ Icc 1 (l / r.gcd l),
      n = r.gcd l * (u * v.val) ∧ (l / r.gcd l).Coprime v.val := by
  rw [← hr.gcd_eq]
  let g := n.gcd l
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hl
  have hgl : g ∣ l := Nat.gcd_dvd_right n l
  have hgn : g ∣ n := Nat.gcd_dvd_left n l
  have hm : 0 < l / g := Nat.div_pos (Nat.le_of_dvd hl hgl) hg
  have hlt : l / g < n / g := by
    apply Nat.lt_of_mul_lt_mul_left (a := g)
    rwa [Nat.mul_div_cancel' hgl, Nat.mul_div_cancel' hgn]
  have hs := mem_sm_of_dvd hn (Nat.div_dvd_of_dvd hgn) (Nat.div_le_self n g)
  obtain ⟨u, hu, hd, he⟩ := exists_large_divisor hs hm
  have hsize := he.resolve_left ((mem_Icc.mp hu).2.trans_lt hlt).ne
  obtain ⟨v, hv⟩ := hd
  have hfact : n = g * (u * v) := by rw [← hv, Nat.mul_div_cancel' hgn]
  have hvd : v ∣ n / g := hv.symm ▸ dvd_mul_left v u
  have hvX : v ≤ X * y / l := by
    apply (Nat.le_div_iff_mul_le hl).mpr
    calc
      v * l = g * (l / g) * v := by rw [Nat.mul_div_cancel' hgl, Nat.mul_comm]
      _ ≤ g * (u * y) * v := Nat.mul_le_mul_right v (Nat.mul_le_mul_left g hsize.le)
      _ = n * y := by rw [hfact]; ac_rfl
      _ ≤ X * y := Nat.mul_le_mul_right y (mem_sm.mp hn).1.2
  have hvsm := mem_sm_of_dvd hn (hvd.trans (Nat.div_dvd_of_dvd hgn)) hvX
  exact ⟨⟨v, hvsm⟩, u, hu, hfact, (Nat.coprime_div_gcd_div_gcd hg).symm.of_dvd_right hvd⟩

private theorem eq_of_modEq_Icc {a b l : ℕ} (ha : a ∈ Icc 1 l) (hb : b ∈ Icc 1 l)
    (hab : a ≡ b [MOD l]) : a = b := by
  rw [mem_Icc] at ha hb
  exact le_antisymm (hab.le_of_lt_add (by omega)) (hab.symm.le_of_lt_add (by omega))

/-- When the modulus covers the interval, each class contains at most one member. -/
theorem card_sm_modEq_le_one (X y l r : ℕ) (hX : X ≤ l) :
    #{n ∈ sm X y | n ≡ r [MOD l]} ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha, hra⟩ := mem_filter.mp ha
  obtain ⟨hb, hrb⟩ := mem_filter.mp hb
  obtain ⟨ha₀, haX⟩ := (mem_sm.mp ha).1
  obtain ⟨hb₀, hbX⟩ := (mem_sm.mp hb).1
  exact eq_of_modEq_Icc (mem_Icc.mpr ⟨ha₀, haX.trans hX⟩)
    (mem_Icc.mpr ⟨hb₀, hbX.trans hX⟩) (hra.trans hrb.symm)

/-- The residue bound, valid also when l exceeds X. -/
theorem card_sm_modEq_le (X y l r : ℕ) (hl : 0 < l) :
    #{n ∈ sm X y | n ≡ r [MOD l]} ≤ 1 + #(sm (X * y / l) y) := by
  let S := {n ∈ sm X y | n ≡ r [MOD l]}
  rw [← card_filter_add_card_filter_not (s := S) (fun n => n ≤ l)]
  apply Nat.add_le_add
  · refine (card_le_card ?_).trans (card_sm_modEq_le_one l y l r le_rfl)
    intro n hn
    obtain ⟨hn, hnl⟩ := mem_filter.mp hn
    obtain ⟨hs, hr⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_sm_of_dvd hs (dvd_refl n) hnl, hr⟩
  · -- On the remaining part of the class, the chosen cofactor determines n.
    let T := {n ∈ S | ¬n ≤ l}
    have hex : ∀ n : ↥T, ∃ v : ↥(sm (X * y / l) y), ∃ u ∈ Icc 1 (l / r.gcd l),
        n.val = r.gcd l * (u * v.val) ∧ (l / r.gcd l).Coprime v.val := by
      intro n
      obtain ⟨hn, hln⟩ := mem_filter.mp n.property
      obtain ⟨hs, hr⟩ := mem_filter.mp hn
      exact exists_residue_factor hs hr hl (lt_of_not_ge hln)
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
    apply card_le_card_of_injective (f := f)
    intro a b hab
    obtain ⟨u, hu, ha, hc⟩ := hf a
    obtain ⟨w, hw, hb, _⟩ := hf b
    rw [← hab] at hb
    have ha' := (mem_filter.mp (mem_filter.mp a.property).1).2
    have hb' := (mem_filter.mp (mem_filter.mp b.property).1).2
    have he : r.gcd l * (u * (f a).val) ≡ r.gcd l * (w * (f a).val)
        [MOD r.gcd l * (l / r.gcd l)] := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right r l), ← ha, ← hb]
      exact ha'.trans hb'.symm
    have hg := Nat.gcd_pos_of_pos_right r hl
    have he' := Nat.ModEq.mul_left_cancel' hg.ne' he
    have huw := eq_of_modEq_Icc hu hw (he'.cancel_right_of_coprime hc)
    exact Subtype.ext (ha.trans (huw ▸ hb.symm))

#print axioms exists_smooth_divisor
#print axioms card_sm_modEq_le_one
#print axioms card_sm_modEq_le
end SmoothEnergy

/-! Power exponents along an arbitrary filter. -/
set_option autoImplicit false
namespace SmoothEnergy
open Filter Topology

variable {ι : Type} {l : Filter ι} {X : ι → ℕ}

structure Rate (l : Filter ι) (X : ι → ℕ) (f : ι → ℝ) (a : ℝ) : Prop where
  height : Tendsto X l atTop
  pos : ∀ᶠ i in l, 0 < f i
  lim : Tendsto (fun i => Real.log (f i) / Real.log (X i)) l (𝓝 a)

abbrev Scale (l : Filter ι) (X Z : ι → ℕ) (a : ℝ) :=
  Rate l X (fun i => (Z i : ℝ)) a

namespace Rate

variable {f g : ι → ℝ} {a b : ℝ} {A B : ι → ℕ}

theorem base (hx : Tendsto X l atTop) : Scale l X X 1 := by
  have ht : Tendsto (fun i => (X i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hx
  refine ⟨hx,ht.eventually (eventually_gt_atTop _),tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with i hi
  exact (div_self (Real.log_pos hi).ne').symm

theorem constant (hx : Tendsto X l atTop) {r : ℝ} (hr : 0 < r) :
    Rate l X (fun _ => r) 0 := by
  have ht : Tendsto (fun i => (X i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hx
  exact ⟨hx,Eventually.of_forall fun _ => hr,
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp ht)⟩

theorem congr (hf : Rate l X f a) (he : f =ᶠ[l] g) : Rate l X g a := by
  refine ⟨hf.height,?_,hf.lim.congr' ?_⟩
  · filter_upwards [he,hf.pos] with i hi hp
    exact (hi ▸ hp : 0 < g i)
  filter_upwards [he] with i hi
  simp only [hi]

theorem mul (hf : Rate l X f a) (hg : Rate l X g b) :
    Rate l X (fun i => f i * g i) (a+b) := by
  refine ⟨hf.height,hf.pos.and hg.pos |>.mono fun _ h => mul_pos h.1 h.2,
    (hf.lim.add hg.lim).congr' ?_⟩
  filter_upwards [hf.pos,hg.pos] with i hi hj
  rw [Real.log_mul hi.ne' hj.ne',add_div]

theorem div (hf : Rate l X f a) (hg : Rate l X g b) :
    Rate l X (fun i => f i / g i) (a-b) := by
  refine ⟨hf.height,hf.pos.and hg.pos |>.mono fun _ h => div_pos h.1 h.2,
    (hf.lim.sub hg.lim).congr' ?_⟩
  filter_upwards [hf.pos,hg.pos] with i hi hj
  rw [Real.log_div hi.ne' hj.ne',sub_div]

theorem power (hf : Rate l X f a) (c : ℝ) :
    Rate l X (fun i => f i ^ c) (c*a) := by
  refine ⟨hf.height,hf.pos.mono fun _ h => Real.rpow_pos_of_pos h _,
    (hf.lim.const_mul c).congr' ?_⟩
  filter_upwards [hf.pos] with i hi
  rw [Real.log_rpow hi,mul_div_assoc]

theorem pow (hf : Rate l X f a) (k : ℕ) :
    Rate l X (fun i => f i ^ k) (k*a) := by
  simpa only [Real.rpow_natCast] using hf.power k

theorem cmp (hf : Rate l X f a) (hg : Rate l X g b) (hab : a < b) :
    ∀ᶠ i in l, f i < g i := by
  filter_upwards [hf.lim.eventually_lt hg.lim hab,hf.pos,hg.pos,
    hf.height.eventually (eventually_gt_atTop 1)] with i hi h₁ h₂ hv
  have hx : 1 < (X i : ℝ) := by exact_mod_cast hv
  exact (Real.log_lt_log_iff h₁ h₂).mp ((div_lt_div_iff_of_pos_right (Real.log_pos hx)).mp hi)

theorem toTop (hf : Rate l X f a) (ha : 0 < a) : Tendsto f l atTop := by
  apply tendsto_atTop.2
  intro c
  filter_upwards [(constant hf.height (r:=max c 1) (by positivity)).cmp hf ha] with i hi
  exact (le_max_left c 1).trans hi.le

theorem squeeze (hf : Rate l X f a) (hg : Rate l X g a) {v : ι → ℝ}
    (hv : ∀ᶠ i in l, f i ≤ v i ∧ v i ≤ g i) : Rate l X v a := by
  refine ⟨hf.height,?_,tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.lim hg.lim ?_ ?_⟩
  · filter_upwards [hf.pos,hv] with i hi hh using hi.trans_le hh.1
  · filter_upwards [hf.pos,hv] with i hi hh
    exact div_le_div_of_nonneg_right (Real.log_le_log hi hh.1) (Real.log_natCast_nonneg _)
  filter_upwards [hf.pos,hv] with i hi hh
  exact div_le_div_of_nonneg_right (Real.log_le_log (hi.trans_le hh.1) hh.2)
    (Real.log_natCast_nonneg _)

theorem plus (hf : Rate l X f a) (hg : Rate l X g b) (hba : b ≤ a) :
    Rate l X (fun i => f i + g i) a := by
  have h₂ : Rate l X (fun i => 2*f i) a := by
    simpa using (constant hf.height (by norm_num : (0:ℝ)<2)).mul hf
  rcases hba.eq_or_lt with he|he
  · subst b
    have hm : Rate l X (fun i => max (f i) (g i)) a := by
      refine ⟨hf.height,hf.pos.mono fun _ h => h.trans_le (le_max_left _ _),?_⟩
      have ht := hf.lim.max hg.lim
      rw [max_self] at ht
      apply ht.congr'
      filter_upwards [hf.pos,hg.pos] with i hi hj
      rcases le_total (f i) (g i) with h|h
      · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right
          (Real.log_le_log hi h) (Real.log_natCast_nonneg _))]
      rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right
          (Real.log_le_log hj h) (Real.log_natCast_nonneg _))]
    have h₂' := (constant hf.height (by norm_num : (0:ℝ)<2)).mul hm
    rw [zero_add] at h₂'
    refine squeeze hf h₂' ?_
    filter_upwards [hg.pos] with i hi
    exact ⟨le_add_of_nonneg_right hi.le, by linarith [le_max_left (f i) (g i),le_max_right (f i) (g i)]⟩
  apply squeeze hf h₂
  filter_upwards [hg.pos,hg.cmp hf he] with i hi hh
  exact ⟨le_add_of_nonneg_right hi.le,by linarith⟩

theorem floor (hf : Rate l X f a) (hf' : ∀ᶠ i in l, 1 ≤ f i) :
    Scale l X (fun i => ⌊f i⌋₊) a := by
  have h₂ := hf.div (constant hf.height (by norm_num : (0:ℝ)<2))
  rw [sub_zero] at h₂
  apply squeeze h₂ hf
  filter_upwards [hf'] with i hi
  have hp : (1:ℝ) ≤ ⌊f i⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hi
  exact ⟨by linarith [Nat.lt_floor_add_one (f i)], Nat.floor_le (zero_le_one.trans hi)⟩

theorem natPos (h : Scale l X A a) : ∀ᶠ i in l, 0 < A i :=
  h.pos.mono fun _ hi => Nat.cast_pos.mp hi

theorem prod (h : Scale l X A a) (h' : Scale l X B b) :
    Scale l X (fun i => A i * B i) (a+b) := by
  exact (h.mul h').congr (Eventually.of_forall fun _ => (Nat.cast_mul _ _).symm)

theorem natpow (h : Scale l X A a) (k : ℕ) :
    Scale l X (fun i => A i ^ k) (k*a) :=
  (h.pow k).congr (Eventually.of_forall fun _ => (Nat.cast_pow _ _).symm)

theorem quotient (h : Scale l X A a) (h' : Scale l X B b) (ha : b < a) :
    Scale l X (fun i => A i / B i) (a-b) := by
  have t := h.div h'
  have u := t.floor ((t.toTop (sub_pos.mpr ha)).eventually (eventually_ge_atTop 1))
  simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using u

theorem pick (hx : Tendsto X l atTop) {r : ℝ} (hr : 0 < r) :
    Scale l X (fun i => ⌊(X i : ℝ)^r⌋₊) r := by
  have h := (base hx).power r
  rw [mul_one] at h
  exact h.floor ((h.toTop hr).eventually (eventually_ge_atTop 1))

theorem heightRate (hx : Tendsto X l atTop) {K : ι → ℝ} {k : ℝ}
    (hk : Tendsto K l (𝓝 k)) (hk₁ : 1 < k) :
    Scale l X (fun i => ⌊Real.log (X i) ^ K i⌋₊) 0 := by
  have ht : Tendsto (fun i => Real.log (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hx)
  have hu : ∀ᶠ i in l, 1 ≤ Real.log (X i) ^ K i := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1),hk.eventually (lt_mem_nhds hk₁)]
      with i hi hj using Real.one_le_rpow hi (zero_le_one.trans hj.le)
  apply floor _ hu
  refine ⟨hx,hu.mono fun _ h => zero_lt_one.trans_le h,?_⟩
  have hv := hk.mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht)
  rw [mul_zero] at hv
  apply hv.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  simp [Real.log_rpow hi,mul_div_assoc]

theorem onNat (hf : Scale l X A a) (hg : Scale l X B b) (h : a < b) :
    ∀ᶠ i in l, A i < B i :=
  (hf.cmp hg h).mono fun _ hi => Nat.cast_lt.mp hi

end Rate

#print axioms Rate.heightRate
end SmoothEnergy

/-! A finite Rankin bound uniform on compact subintervals of (0,1).
Charging every integer cutoff, including composites, loses the prime-counting
logarithm but suffices when the exponent has a fixed positive margin. -/

set_option autoImplicit false
namespace SmoothEnergy
open Finset

/-- Constant for exponents in [a,b]. -/
noncomputable def rankinConst (a b : ℝ) := ((1 - (2 : ℝ)^(-a)) * (1-b))⁻¹

theorem rankinConst_pos {a b : ℝ} (ha : 0 < a) (hb : b < 1) : 0 < rankinConst a b :=
  inv_pos.mpr (mul_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos ha))) (sub_pos.mpr hb))

/-- The new terms have a factor k+1. Removing it puts their quotients
back in the same finite set, so one geometric factor pays for the step. -/
private theorem rankin_step (Z k : ℕ) (s : ℝ) :
    (1 - ((k+1 : ℕ) : ℝ)^(-s)) * (∑ n ∈ sm Z (k+1), (n : ℝ)^(-s)) ≤
      ∑ n ∈ sm Z k, (n : ℝ)^(-s) := by
  let A := sm Z (k+1)
  let B := A.image ((k+1) * ·)
  let w (n : ℕ) := (n : ℝ)^(-s)
  have hw (n : ℕ) : 0 ≤ w n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsub : A ⊆ sm Z k ∪ B := by
    intro n hn
    apply mem_union.mpr
    by_cases hd : k+1 ∣ n
    · right
      have hle := (Nat.div_le_self n (k+1)).trans (mem_sm.mp hn).1.2
      exact mem_image.mpr ⟨_, mem_sm_of_dvd hn (Nat.div_dvd_of_dvd hd) hle, Nat.mul_div_cancel' hd⟩
    · left
      obtain ⟨hi, hs⟩ := mem_sm.mp hn
      refine mem_sm.mpr ⟨hi, fun p hp hpn => ?_⟩
      have hle := hs p hp hpn
      have hne : p ≠ k+1 := fun he => hd (he ▸ hpn)
      omega
  have hB : ∑ n ∈ B, w n = ((k+1 : ℕ) : ℝ)^(-s) * ∑ n ∈ A, w n := by
    unfold B
    rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) he), mul_sum]
    refine sum_congr rfl fun n _ => ?_
    unfold w
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  rw [sub_mul, one_mul, sub_le_iff_le_add]
  calc
    ∑ n ∈ A, w n ≤ ∑ n ∈ sm Z k ∪ B, w n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hw n)
    _ ≤ (∑ n ∈ sm Z k, w n) + ∑ n ∈ B, w n := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun n _ => hw n)
    _ = _ := by rw [hB]

/-- The increment of x^(1-s) controls the last summand in the power sum. -/
private theorem rankin_increment {x s : ℝ} (hx : 1 ≤ x) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (1-s) * x^(-s) ≤ x^(1-s) - (x-1)^(1-s) := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have ht := rpow_one_add_le_one_add_mul_self
    (neg_le_neg ((div_le_one hx').mpr hx))
    (sub_nonneg.mpr hs') (sub_le_self 1 hs)
  rw [show 1 + -(1 / x) = (x-1)/x by field_simp; ring,
    Real.div_rpow (sub_nonneg.mpr hx) hx'.le, div_le_iff₀ (Real.rpow_pos_of_pos hx' _)] at ht
  refine le_trans (le_of_eq ?_) (sub_le_sub_left ht (x^(1-s)))
  rw [show -s = (1-s)-1 by ring, Real.rpow_sub_one hx'.ne']
  ring

private theorem rankin_factor {a b s x : ℝ} (ha : 0 < a) (hb : b < 1)
    (has : a ≤ s) (hsb : s ≤ b) (hx : 2 ≤ x) :
    (1 - x^(-s))⁻¹ ≤ Real.exp (rankinConst a b * (x^(1-s) - (x-1)^(1-s))) := by
  have hs := ha.trans_le has
  have hx' := zero_lt_two.trans_le hx
  have hv : x^(-s) ≤ (2 : ℝ)^(-a) :=
    (Real.rpow_le_rpow_of_nonpos zero_lt_two hx (neg_nonpos.mpr hs.le)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg has))
  have h₂ := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos ha))
  have hv' := h₂.trans_le (sub_le_sub_left hv 1)
  have hb' := sub_pos.mpr hb
  rw [← Real.log_le_iff_le_exp (inv_pos.mpr hv')]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hv')).trans ?_
  calc
    _ = x^(-s) / (1 - x^(-s)) := by field_simp; ring
    _ ≤ x^(-s) / (1 - (2 : ℝ)^(-a)) :=
      div_le_div_of_nonneg_left (by positivity) h₂ (sub_le_sub_left hv 1)
    _ = rankinConst a b * ((1-b) * x^(-s)) := by unfold rankinConst; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left hsb 1) (by positivity)).trans
        (rankin_increment (one_le_two.trans hx) hs.le (hsb.trans hb.le))) (rankinConst_pos ha hb).le

private theorem rankin_small (Z y : ℕ) (s : ℝ) (hy : y ≤ 1) :
    ∑ n ∈ sm Z y, (n : ℝ)^(-s) ≤ 1 := by
  have hsub : sm Z y ⊆ {1} := by
    intro n hn
    apply mem_singleton.mpr
    by_contra hne
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne
    exact hp.one_lt.not_ge (((mem_sm.mp hn).2 p hp hpn).trans hy)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  simp

theorem sum_sm_rankin (Z y : ℕ) {a b s : ℝ} (ha : 0 < a) (hb : b < 1)
    (has : a ≤ s) (hsb : s ≤ b) :
    ∑ n ∈ sm Z y, (n : ℝ)^(-s) ≤ Real.exp (rankinConst a b * (y : ℝ)^(1-s)) := by
  have hc := rankinConst_pos ha hb
  induction y with
  | zero =>
    exact (rankin_small Z 0 s (by decide)).trans (Real.one_le_exp_iff.mpr (by positivity))
  | succ k ih =>
    by_cases hk : k = 0
    · exact (rankin_small Z (k+1) s (by omega)).trans (Real.one_le_exp_iff.mpr (by positivity))
    have hx : (2 : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k+1 by omega)
    have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_two.trans_le hx)
      (neg_neg_of_pos (ha.trans_le has)))
    refine ((le_inv_mul_iff₀ hp).mpr ((rankin_step Z k s).trans ih)).trans ?_
    refine (mul_le_mul_of_nonneg_right (rankin_factor ha hb has hsb hx) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, Nat.cast_succ, add_sub_cancel_right]
    ring_nf

/-- Uniform finite Rankin bound, including Z = 0 and y = 0. -/
theorem card_sm_rankin (Z y : ℕ) {a b s : ℝ} (ha : 0 < a) (hb : b < 1)
    (has : a ≤ s) (hsb : s ≤ b) :
    (#(sm Z y) : ℝ) ≤ (Z : ℝ)^s * Real.exp (rankinConst a b * (y : ℝ)^(1-s)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_sm_rankin Z y ha hb has hsb) (by positivity))
  rw [mul_sum]
  calc
    _ = ∑ _ ∈ sm Z y, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn₀, hnZ⟩ := (mem_sm.mp hn).1
      have hp : 0 < (n : ℝ) := by exact_mod_cast hn₀
      rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hp _)]
      exact Real.rpow_le_rpow hp.le (Nat.cast_le.mpr hnZ) (ha.trans_le has).le

#print axioms sum_sm_rankin
#print axioms card_sm_rankin
end SmoothEnergy

/-! Smooth counts with a logarithmic prime cutoff and a varying exponent. -/

set_option autoImplicit false
namespace SmoothEnergy
open Filter Finset
open scoped Topology

/-- Uniform upper bound over a compact K interval, with Z unrestricted.
The ε margin in the Rankin exponent pays for the logarithmic cutoff. -/
theorem card_sm_log_pow {K₀ K₁ ε : ℝ} (h₀ : 1 < K₀) (_h₁ : K₀ ≤ K₁)
    (he : 0 < ε) (he' : ε < 1 / K₁) :
    ∀ᶠ X : ℕ in atTop, ∀ K : ℝ, K₀ ≤ K → K ≤ K₁ → ∀ Z y : ℕ,
      (y : ℝ) ≤ (Real.log X)^K →
      (#(sm Z y) : ℝ) ≤ (Z : ℝ)^(1 - 1/K + ε) * (X : ℝ)^ε := by
  let a := 1 - 1/K₀
  let b := 1 - 1/K₁ + ε
  have hk₀ := zero_lt_one.trans h₀
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hk₀).mpr h₀)
  have hb : b < 1 := by unfold b; linarith
  have hc := rankinConst_pos ha hb
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop he).comp ht).eventually (eventually_ge_atTop (rankinConst a b / ε)),
    eventually_gt_atTop (0 : ℕ)] with X hl hu hX K hlo hhi Z y hy
  let L := Real.log X
  let s := 1 - 1/K + ε
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hk := hk₀.trans_le hlo
  have has : a ≤ s := by
    unfold a s
    linarith only [he, one_div_le_one_div_of_le hk₀ hlo]
  have hsb : s ≤ b := by
    unfold s b
    linarith only [one_div_le_one_div_of_le hk hhi]
  have hpow : (y : ℝ)^(1-s) ≤ L^(1-ε) := by
    refine (Real.rpow_le_rpow (by positivity) hy (sub_nonneg.mpr (hsb.trans hb.le))).trans ?_
    rw [← Real.rpow_mul hL.le]
    apply Real.rpow_le_rpow_of_exponent_le hl
    calc
      K * (1-s) = 1 - ε*K := by unfold s; field_simp; ring
      _ ≤ _ := sub_le_sub_left (le_mul_of_one_le_right he.le (h₀.le.trans hlo)) 1
  have hscale : rankinConst a b * (y : ℝ)^(1-s) ≤ L*ε := by
    have hC : rankinConst a b ≤ L^ε * ε := (div_le_iff₀ he).mp hu
    refine (mul_le_mul hC hpow (by positivity) (by positivity)).trans_eq ?_
    rw [mul_right_comm, ← Real.rpow_add hL, add_sub_cancel, Real.rpow_one]
  refine (card_sm_rankin Z y ha hb has hsb).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hX)]
  exact Real.exp_le_exp.mpr hscale

/-- Along any filter, a convergent K and a positive limiting log scale for Z
give the upper rate. The cutoff is computed from X for every value of Z. -/
theorem upper_rate {ι : Type} {l : Filter ι} {X Z : ι → ℕ} {K : ι → ℝ} {k z : ℝ}
    (hx : Tendsto X l atTop) (hk : Tendsto K l (𝓝 k)) (hk₁ : 1 < k)
    (hz : Tendsto (fun i => Real.log (Z i) / Real.log (X i)) l (𝓝 z))
    (hz₁ : 0 < z) (e : ℝ) (he : (1-1/k)*z < e) :
    ∀ᶠ i in l, Real.log (sm (Z i) ⌊Real.log (X i) ^ K i⌋₊).card / Real.log (X i) < e := by
  obtain ⟨a, ha, hak⟩ := exists_between hk₁
  let b := k+1
  have hkb : k < b := lt_add_one _
  have hk₀ := zero_lt_one.trans hk₁
  have hb := hk₀.trans hkb
  have hz' : 0 < z+1 := by positivity
  obtain ⟨ε, he₀, hε⟩ := exists_between (lt_min (one_div_pos.mpr hb)
    (div_pos (sub_pos.mpr he) hz'))
  obtain ⟨he₁, he₂⟩ := lt_min_iff.mp hε
  have hlim : Tendsto (fun i => (1 - 1/K i + ε) * (Real.log (Z i) / Real.log (X i)) + ε)
      l (𝓝 ((1 - 1/k + ε)*z + ε)) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.div hk hk₀.ne')).add tendsto_const_nhds).mul
      hz).add tendsto_const_nhds
  have htarget : (1 - 1/k + ε)*z + ε < e := by linarith only [(lt_div_iff₀ hz').mp he₂]
  have ht : Tendsto (fun i => Real.log (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hx)
  filter_upwards [hx.eventually (card_sm_log_pow ha (hak.trans hkb).le he₀ he₁),
    hk.eventually (lt_mem_nhds hak), hk.eventually (gt_mem_nhds hkb),
    hz.eventually (lt_mem_nhds hz₁), ht.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds htarget)] with i hu hlo hhi hzpos hl hi
  have hX := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg _)).mp hl)
  have hZ := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg _)).mp
    ((div_pos_iff_of_pos_right hl).mp hzpos))
  let y := ⌊Real.log (X i) ^ K i⌋₊
  have hsm : 0 < (#(sm (Z i) y) : ℝ) := by
    apply Nat.cast_pos.mpr
    refine card_pos.mpr ⟨1, mem_sm.mpr ⟨⟨le_rfl, Nat.cast_pos.mp hZ⟩, ?_⟩⟩
    intro p hp hd
    exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
  have hbound := Real.log_le_log hsm (hu (K i) hlo.le hhi.le (Z i) y (Nat.floor_le (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hZ, Real.log_rpow hX] at hbound
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hbound hl.le) ?_
  rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hl.ne']
  exact hi

#print axioms card_sm_log_pow
#print axioms upper_rate
end SmoothEnergy

/-! A lower bound for smooth numbers from products of ordered tuples of primes.
The logarithmic estimate makes the loss from rounding the tuple length explicit. -/

set_option autoImplicit false
namespace SmoothEnergy
open Finset

/-- Every product of j primes up to y is smooth. Its ordered representations
form a subset of the j! permutations of one of them. -/
theorem sm_lower_primeCounting_nat {Z y j : ℕ} (hp : y^j ≤ Z) :
    Nat.primeCounting y ^ j ≤ j.factorial * (sm Z y).card := by
  let P (f : Fin j → ↥(Nat.primesLE y)) := ∏ i, (f i).val
  let factors (f : Fin j → ↥(Nat.primesLE y)) := List.ofFn fun i => (f i).val
  have hinj : Function.Injective factors := by
    intro f g he
    have h := List.ofFn_injective he
    exact funext fun i => Subtype.ext (congrFun h i)
  have hprime (f : Fin j → ↥(Nat.primesLE y)) : ∀ p ∈ factors f, p.Prime :=
    List.forall_mem_ofFn_iff.mpr fun i => Nat.prime_of_mem_primesLE (f i).property
  have him : univ.image P ⊆ sm Z y := by
    intro z hz
    obtain ⟨f,_,rfl⟩ := mem_image.mp hz
    refine mem_sm.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · exact prod_pos fun i _ => (Nat.prime_of_mem_primesLE (f i).property).pos
    · refine le_trans ?_ hp
      simpa only [card_univ, Fintype.card_fin] using
        prod_le_pow_card univ (fun i => (f i).val) y
          (fun i _ => Nat.le_of_mem_primesLE (f i).property)
    · intro p hprimep hd
      obtain ⟨i,_,hi⟩ := (hprimep.prime.dvd_finsetProd_iff (fun i => (f i).val)).mp hd
      exact (Nat.le_of_dvd (Nat.prime_of_mem_primesLE (f i).property).pos hi).trans
        (Nat.le_of_mem_primesLE (f i).property)
  have hfiber (z : ℕ) (hz : z ∈ univ.image P) :
      #{g | P g = z} ≤ j.factorial := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp hz
    have hsub : (univ.filter (fun g => P g = P f)).image factors ⊆
        (factors f).permutations.toFinset := by
      intro l hl
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hl
      have he : (factors g).prod = (factors f).prod := by
        simpa only [factors,Fin.prod_ofFn,P] using (mem_filter.mp hg).2
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr
        ((Nat.primeFactorsList_unique he (hprime g)).trans
          (Nat.primeFactorsList_unique rfl (hprime f)).symm))
    rw [← card_image_of_injective _ hinj]
    refine (card_le_card hsub).trans ?_
    simpa only [List.length_permutations, factors, List.length_ofFn] using
      (factors f).permutations.toFinset_card_le
  calc
    _ = (univ : Finset (Fin j → ↥(Nat.primesLE y))).card := by simp
    _ = ∑ z ∈ univ.image P, #{g | P g = z} := card_eq_sum_card_image P univ
    _ ≤ ∑ _ ∈ univ.image P, j.factorial := sum_le_sum hfiber
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_le_card him)

theorem sm_lower_primeCounting {Z y j : ℕ} (hp : y^j ≤ Z) :
    (Nat.primeCounting y : ℝ)^j ≤ (j.factorial : ℝ) * (sm Z y).card := by
  exact_mod_cast sm_lower_primeCounting_nat hp

/-- A convenient explicit form of the Chebyshev lower bound. -/
theorem primeCounting_lower {y : ℕ} (hy : 5 ≤ y) :
    (y : ℝ) / (4 * Real.log y) ≤ Nat.primeCounting y := by
  have hy' : (5 : ℝ) ≤ y := by exact_mod_cast hy
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have h₂ : (1 : ℝ)/2 ≤ Real.log 2 := by
    have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at hu
    linarith
  have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (y+1)/2^3 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hu
  refine le_trans ?_ (Chebyshev.pi_ge y)
  rw [div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hlog.le
  push_cast at hu
  nlinarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (y : ℝ) - 3 by linarith)]

theorem sm_lower_chebyshev {Z y j : ℕ} (hy : 5 ≤ y) (hp : y^j ≤ Z) :
    ((y : ℝ) / (4 * Real.log y))^j ≤ (j.factorial : ℝ) * (sm Z y).card := by
  exact (pow_le_pow_left₀ (by positivity) (primeCounting_lower hy) j).trans
    (sm_lower_primeCounting hp)

/-- Replacing the factorial by j^j gives a bound without a factorial. -/
theorem sm_lower_power {Z y j : ℕ} (hy : 5 ≤ y) (hj : 0 < j) (hp : y^j ≤ Z) :
    ((y : ℝ) / (4 * Real.log y * j))^j ≤ (sm Z y).card := by
  rw [div_mul_eq_div_div, div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (sm_lower_chebyshev hy hp).trans ?_
  rw [mul_comm ((sm Z y).card : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow j) (Nat.cast_nonneg _)

/-- Choose j = floor(log Z / log y). This estimate is uniform and explicit
throughout 5 ≤ y ≤ Z with 4 log Z ≤ y. -/
theorem sm_lower_log {Z y : ℕ} (hy : 5 ≤ y) (hyZ : y ≤ Z)
    (hsize : 4 * Real.log Z ≤ y) :
    (Real.log Z / Real.log y - 1) * (Real.log y - Real.log (4 * Real.log Z)) ≤
      Real.log (sm Z y).card := by
  have hy' : (5 : ℝ) ≤ y := by exact_mod_cast hy
  have hyZ' : (y : ℝ) ≤ Z := by exact_mod_cast hyZ
  have hy₀ : (0 : ℝ) < y := by linarith
  have hZ₀ : (0 : ℝ) < Z := hy₀.trans_le hyZ'
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlyZ := Real.log_le_log hy₀ hyZ'
  have hlZ := hly.trans_le hlyZ
  let j := ⌊Real.log Z / Real.log y⌋₊
  have hj : 0 < j := Nat.le_floor (by simpa using (one_le_div hly).mpr hlyZ)
  have hj' : (j : ℝ) * Real.log y ≤ Real.log Z :=
    (le_div_iff₀ hly).mp (Nat.floor_le (by positivity))
  have hp : y^j ≤ Z := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow, ← Real.log_le_log_iff (by positivity) hZ₀, Real.log_pow]
    exact hj'
  have hbound : ((y : ℝ) / (4 * Real.log Z))^j ≤ (sm Z y).card := by
    refine le_trans ?_ (sm_lower_power hy hj hp)
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_left hy₀.le (by positivity)
    linarith
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_pow, Real.log_div hy₀.ne' (by positivity)] at hlog
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)
    (sub_nonneg.mpr (Real.log_le_log (by positivity) hsize))) hlog

open Filter
open scoped Topology

/-- The lower exponent along arbitrary families, allowing the exponent K of the
smoothness cutoff to vary and converge to any fixed k greater than one. -/
theorem lower_rate {ι : Type} {l : Filter ι} {X Z : ι → ℕ} {K : ι → ℝ} {k z : ℝ}
    (hx : Tendsto X l atTop) (hk : Tendsto K l (𝓝 k)) (hk₁ : 1 < k)
    (hz : Tendsto (fun i => Real.log (Z i) / Real.log (X i)) l (𝓝 z)) (hz₁ : 0 < z)
    (e : ℝ) (he : e < (1-1/k)*z) :
    ∀ᶠ i in l, e < Real.log (sm (Z i) ⌊Real.log (X i) ^ K i⌋₊).card / Real.log (X i) := by
  let x (i : ι) := Real.log (X i)
  let w (i : ι) := Real.log (Z i)
  let d (i : ι) := Real.log (x i)
  let y (i : ι) := ⌊x i ^ K i⌋₊
  let v (i : ι) := Real.log (y i)
  let u (i : ι) := Real.log (4*w i)
  change Tendsto (fun i => w i / x i) l (𝓝 z) at hz
  have hk₀ := zero_lt_one.trans hk₁
  have hX : Tendsto x l atTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hx)
  have hd : Tendsto d l atTop := Real.tendsto_log_atTop.comp hX
  have hw : Tendsto w l atTop := by
    refine (hz.pos_mul_atTop hz₁ hX).congr' ?_
    filter_upwards [hX.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  have hpow : Tendsto (fun i => x i ^ K i) l atTop := by
    refine (Real.tendsto_exp_atTop.comp (hd.atTop_mul_pos hk₀ hk)).congr' ?_
    filter_upwards [hX.eventually (eventually_gt_atTop 0)] with i hi
    exact (Real.rpow_def_of_pos hi _).symm
  have hy : Tendsto y l atTop := tendsto_nat_floor_atTop.comp hpow
  have hv : Tendsto (fun i => v i / d i) l (𝓝 k) := by
    have herr : Tendsto (fun i => Real.log ((y i : ℝ) / x i ^ K i) / d i) l (𝓝 0) :=
      ((tendsto_nat_floor_div_atTop.comp hpow).log one_ne_zero).div_atTop hd
    have hl := herr.add hk
    rw [zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [hy.eventually (eventually_gt_atTop 0),
      hX.eventually (eventually_gt_atTop 0), hd.eventually (eventually_gt_atTop 0)] with i hy' hx' hd'
    rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hx']
    change (v i - K i * d i) / d i + K i = v i / d i
    field_simp
    ring
  have hu : Tendsto (fun i => u i / d i) l (𝓝 1) := by
    have herr := ((hz.const_mul 4).log (by positivity)).div_atTop hd
    have hl := herr.add (tendsto_const_nhds (x := (1:ℝ)))
    rw [zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [hw.eventually (eventually_gt_atTop 0),
      hX.eventually (eventually_gt_atTop 0), hd.eventually (eventually_gt_atTop 0)] with i hw' hx' hd'
    change Real.log (4 * (w i / x i)) / d i + 1 = u i / d i
    rw [← mul_div_assoc, Real.log_div (by positivity) hx'.ne']
    change (u i - d i) / d i + 1 = u i / d i
    field_simp
    ring
  have hvx : Tendsto (fun i => v i / x i) l (𝓝 0) := by
    have hdx : Tendsto (fun i => d i / x i) l (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hX
    have hl := hv.mul hdx
    rw [mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_div_cancel₀ hi.ne'
  have htarget := ((tendsto_const_nhds (x := (1:ℝ))).sub (hu.div hv hk₀.ne')).mul (hz.sub hvx)
  rw [sub_zero] at htarget
  filter_upwards [htarget.eventually (lt_mem_nhds he), hvx.eventually_lt hz hz₁,
    hu.eventually_lt hv hk₁, hy.eventually (eventually_ge_atTop 5),
    hw.eventually (eventually_gt_atTop 0), hX.eventually (eventually_gt_atTop 0),
    hd.eventually (eventually_gt_atTop 0)] with i hmain hvw huv hy' hw' hx' hd'
  have hy₁ : (1:ℝ) < y i := by exact_mod_cast (show 1 < y i by omega)
  have hv₀ : 0 < v i := Real.log_pos hy₁
  have hZ₀ : (0:ℝ) < Z i := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg _)).mp hw')
  have hyZ : y i ≤ Z i := by
    exact_mod_cast (Real.log_le_log_iff (zero_lt_one.trans hy₁) hZ₀).mp
      ((div_lt_div_iff_of_pos_right hx').mp hvw).le
  have hsize : 4 * w i ≤ y i :=
    (Real.log_le_log_iff (by positivity) (zero_lt_one.trans hy₁)).mp
      ((div_lt_div_iff_of_pos_right hd').mp huv).le
  refine hmain.trans_le ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (sm_lower_log hy' hyZ hsize) hx'.le)
  change (1 - u i / d i / (v i / d i)) * (w i / x i - v i / x i) ≤
    (w i / v i - 1) * (v i - u i) / x i
  apply le_of_eq
  field_simp

#print axioms lower_rate

#print axioms sm_lower_primeCounting_nat
#print axioms sm_lower_primeCounting
#print axioms primeCounting_lower
#print axioms sm_lower_chebyshev
#print axioms sm_lower_power
#print axioms sm_lower_log
end SmoothEnergy

set_option autoImplicit false
namespace SmoothEnergy
open Finset

def quadruples (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (S ×ˢ S ×ˢ S ×ˢ S).filter fun p => p.1 + p.2.1 = p.2.2.1 + p.2.2.2

noncomputable def moduli (Q y : ℕ) := (sm (Q*y) y).filter (Q ≤ ·)

end SmoothEnergy

set_option autoImplicit false
namespace SmoothEnergy
open Filter Topology

noncomputable abbrev cut {ι : Type} (X : ι → ℕ) (K : ι → ℝ) (i : ι) := ⌊Real.log (X i)^K i⌋₊

variable {ι : Type} {l : Filter ι} {X Z : ι → ℕ} {K : ι → ℝ} {k z : ℝ}
theorem Rate.count (h : Scale l X Z z) (hk : Tendsto K l (𝓝 k)) (hk₁ : 1 < k)
    (hz : 0 < z) :
    Scale l X (fun i => (sm (Z i) (cut X K i)).card) ((1-1/k)*z) := by
  refine ⟨h.height,?_,tendsto_order.mpr ⟨lower_rate h.height hk hk₁ h.lim hz,
    upper_rate h.height hk hk₁ h.lim hz⟩⟩
  filter_upwards [h.natPos] with i hi
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,mem_sm.mpr
    ⟨⟨le_rfl,hi⟩,fun p hp hd => (hp.not_dvd_one hd).elim⟩⟩)

theorem Rate.fiber (h : Scale l X Z z) (hk : Tendsto K l (𝓝 k)) (hk₁ : 1 < k)
    (hz : 0 < z) :
    Rate l X (fun i => 1 + ((sm (Z i) (cut X K i)).card:ℝ)) ((1-1/k)*z) := by
  have ha : 0 < 1-1/k := sub_pos.mpr ((div_lt_one (by linarith : 0 < k)).mpr hk₁)
  exact ((h.count hk hk₁ hz).plus (Rate.constant h.height one_pos)
    (mul_nonneg ha.le hz.le)).congr (Eventually.of_forall fun i => add_comm _ _)

end SmoothEnergy

/-! At a limiting logarithmic exponent k > 1, the smooth reciprocal
sum with exponent 1 - 1/k has exponent zero. The same estimate bounds every smaller counting range. -/

set_option autoImplicit false
namespace SmoothEnergy
open Filter Topology Finset

variable {ι : Type} {l : Filter ι} {X : ι → ℕ} {K : ι → ℝ} {k ε : ℝ}

/-- Shift the Rankin exponent slightly above 1 - 1/k. The shift costs at
most one small power of X and makes the logarithm of the Rankin factor o(log X). -/
theorem sum_sm_alpha_le (hx : Tendsto X l atTop) (hk : Tendsto K l (𝓝 k)) (hk₁ : 1 < k) (he : 0 < ε) :
    ∀ᶠ i in l, ∑ g ∈ sm (X i) (cut X K i), (g : ℝ)^(-(1-1/k)) ≤ (X i : ℝ)^ε := by
  have hkpos : 0 < k := zero_lt_one.trans hk₁
  have hα : 0 < 1 - 1/k := sub_pos.mpr ((div_lt_one hkpos).mpr hk₁)
  obtain ⟨d, hd, hd'⟩ := exists_between
    (lt_min (half_pos he) (one_div_pos.mpr hkpos))
  obtain ⟨hdε, hd₂⟩ := lt_min_iff.mp hd'
  let s := 1 - 1/k + d
  have hs : 0 < s := add_pos hα hd
  have hs' : s < 1 := by unfold s; linarith
  have ht : Tendsto (fun i => Real.log (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hx)
  have h₁ : k * (1-s) < 1-d := by
    unfold s
    nlinarith only [mul_one_div_cancel (ne_of_gt hkpos), mul_lt_mul_of_pos_right hk₁ hd]
  filter_upwards [hx.eventually (eventually_ge_atTop 1), ht.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop hd).comp ht).eventually (eventually_ge_atTop (rankinConst s s / d)),
    (hk.mul_const (1-s)).eventually (gt_mem_nhds h₁)] with i hX hl hc hk'
  let L := Real.log (X i)
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hx₁ : (1 : ℝ) ≤ X i := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans_le hx₁
  have hcut : (cut X K i : ℝ)^(1-s) ≤ L^(1-d) := by
    have hy : (cut X K i : ℝ) ≤ L^(K i) := Nat.floor_le (by positivity)
    refine (Real.rpow_le_rpow (by positivity) hy (sub_nonneg.mpr hs'.le)).trans ?_
    rw [← Real.rpow_mul hL.le]
    exact Real.rpow_le_rpow_of_exponent_le hl hk'.le
  have hr : Real.exp (rankinConst s s * (cut X K i : ℝ)^(1-s)) ≤ (X i : ℝ)^d := by
    rw [Real.rpow_def_of_pos hx₀]
    apply Real.exp_le_exp.mpr
    have hC : rankinConst s s ≤ L^d * d := (div_le_iff₀ hd).mp hc
    refine (mul_le_mul hC hcut (by positivity) (by positivity)).trans_eq ?_
    rw [mul_right_comm, ← Real.rpow_add hL, add_sub_cancel, Real.rpow_one]
  calc
    _ ≤ (X i : ℝ)^d * ∑ g ∈ sm (X i) (cut X K i), (g : ℝ)^(-s) := by
      rw [mul_sum]
      refine sum_le_sum fun g hg => ?_
      obtain ⟨hg₀, hgX⟩ := (mem_sm.mp hg).1
      have hgp : 0 < (g : ℝ) := Nat.cast_pos.mpr hg₀
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hgp.le (Nat.cast_le.mpr hgX) hd.le) (by positivity))
      rw [← Real.rpow_add hgp, show d + -s = -(1-1/k) by unfold s; ring]
    _ ≤ (X i : ℝ)^d * (X i : ℝ)^d := mul_le_mul_of_nonneg_left
      ((sum_sm_rankin _ _ hs hs' le_rfl le_rfl).trans hr) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hx₀]
      exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)

/-- Uniform in Z, including the range where log Z / log X tends to zero. -/
theorem card_sm_alpha_le (hx : Tendsto X l atTop) (hk : Tendsto K l (𝓝 k)) (hk₁ : 1 < k) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ Z : ℕ, Z ≤ X i →
      ((sm Z (cut X K i)).card : ℝ) ≤ (Z : ℝ)^(1-1/k) * (X i : ℝ)^ε := by
  filter_upwards [sum_sm_alpha_le hx hk hk₁ he] with i h Z hZ
  have hsub : sm Z (cut X K i) ⊆ sm (X i) (cut X K i) :=
    fun g hg => mem_sm_of_dvd hg (dvd_refl _) ((mem_sm.mp hg).1.2.trans hZ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans h) (by positivity))
  rw [mul_sum]
  calc
    _ = ∑ _ ∈ sm Z (cut X K i), (1 : ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨hg₀, hgZ⟩ := (mem_sm.mp hg).1
      have hp : 0 < (g : ℝ) := Nat.cast_pos.mpr hg₀
      rw [Real.rpow_neg hp.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hp _)]
      exact Real.rpow_le_rpow hp.le (Nat.cast_le.mpr hgZ) (sub_nonneg.mpr ((div_lt_one (zero_lt_one.trans hk₁)).mpr hk₁).le)

#print axioms sum_sm_alpha_le
#print axioms card_sm_alpha_le
end SmoothEnergy

/-! Heavy projections bound the tensor capacity. Squarefreeness lets us
count the lifts of a complete prime residue tuple in a single class. -/

set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset
open scoped Classical
noncomputable section

def Good (α : ℝ) (H : Finset ℕ) (q : ℕ) (R : ℝ) : Finset ℕ :=
  H.filter fun x => ∀ l : ℕ, l ∣ q → heavy H l
    ((H.card : ℝ) * (l : ℝ)^(-α) / R) x

variable {α : ℝ} {H : Finset ℕ} {q x l y U V X : ℕ} {R : ℝ}

theorem mem_Good : x ∈ Good α H q R ↔ x ∈ H ∧ ∀ l : ℕ, l ∣ q →
    heavy H l ((H.card : ℝ) * (l : ℝ)^(-α) / R) x :=
  mem_filter

theorem primeFactors_list_prod (hq : Squarefree q) : q.primeFactors.toList.prod = q := by
  rw [prod_toList, Nat.prod_primeFactors_of_squarefree hq]

private theorem modEq_of_primes_le {a b : ℕ} (hq : Squarefree q) (hab : a ≤ b)
    (h : ∀ p ∈ q.primeFactors.toList, a % p = b % p) : a ≡ b [MOD q] := by
  apply (Nat.modEq_iff_dvd' hab).mpr
  by_cases he : b - a = 0
  · rw [he]; exact dvd_zero _
  have hh : q.primeFactors ⊆ (b-a).primeFactors := by
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      ((Nat.modEq_iff_dvd' hab).mp (h p (mem_toList.mpr hp))) he
  simpa only [Nat.prod_primeFactors_of_squarefree hq] using
    (Nat.prod_primeFactors_dvd_iff he).mpr hh

theorem modEq_of_primes {a b : ℕ} (hq : Squarefree q)
    (h : ∀ p ∈ q.primeFactors.toList, a % p = b % p) : a ≡ b [MOD q] := by
  rcases le_total a b with hle | hle
  · exact modEq_of_primes_le hq hle h
  exact (modEq_of_primes_le hq hle fun p hp => (h p hp).symm).symm

theorem good_residues_le (H : Finset ℕ) (hR : 0 < R) (hl : 0 < l) (hd : l ∣ q) :
    ((residues (Good α H q R) l).card : ℝ) ≤ R * (l : ℝ)^α := by
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp only [Good, filter_empty, residues, image_empty, card_empty, Nat.cast_zero]
    positivity
  have hc : 0 < (H.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hH)
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hF : 0 < (H.card : ℝ) * (l : ℝ)^(-α) / R := by positivity
  refine (heavy_card_le hF (fun _ hx => (mem_Good.mp hx).2 l hd)).trans_eq ?_
  have hp := Real.rpow_pos_of_pos hl' α
  rw [Real.rpow_neg hl'.le]
  field_simp

end
end SmoothEnergy.Tree

/-! Pruning a bipartite graph by deleting low-degree vertices. -/
set_option autoImplicit false
namespace SmoothEnergy.Inc
open Finset

private theorem edge_swap {ι : Type} (S T : Finset ι) (E : ι → ι → Prop) [DecidableRel E] :
    (∑ i ∈ S, (T.filter (E i)).card) = ∑ k ∈ T, (S.filter (fun i => E i k)).card := by
  have hc (i : ι) : (T.filter (E i)).card = ∑ k ∈ T, if E i k then 1 else 0 := by simp
  simp_rw [hc]
  rw [sum_comm]
  simp only [sum_boole, Nat.cast_id]

private theorem prune_left {ι : Type} [DecidableEq ι] {S T : Finset ι} {E : ι → ι → Prop}
    [DecidableRel E] {L : ℕ} (h : (S.card + T.card)*L < ∑ i ∈ S, (T.filter (E i)).card)
    {i : ι} (hi : i ∈ S) (hle : (T.filter (E i)).card ≤ L) :
    ((S.erase i).card + T.card)*L < ∑ j ∈ S.erase i, (T.filter (E j)).card := by
  have hc : (S.erase i).card + 1 = S.card := by
    rw [card_erase_of_mem hi, Nat.sub_add_cancel (card_pos.mpr ⟨i,hi⟩)]
  rw [← sum_erase_add _ _ hi, ← hc] at h
  linarith

/-- A bipartite graph with more than L edges per vertex overall contains
a nonempty induced bipartite graph of minimum degree strictly above L. -/
theorem dense {ι : Type} (S T : Finset ι) (E : ι → ι → Prop) [DecidableRel E]
    (L : ℕ) (h : (S.card + T.card)*L < ∑ i ∈ S, (T.filter (E i)).card) :
    ∃ A B : Finset ι, A ⊆ S ∧ B ⊆ T ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ i ∈ A, L < (B.filter (E i)).card) ∧ ∀ k ∈ B, L < (A.filter (fun i => E i k)).card := by
  classical
  induction n : S.card + T.card using Nat.strong_induction_on generalizing S T with
  | h n ih =>
    by_cases hS : ∀ i ∈ S, L < (T.filter (E i)).card
    · by_cases hT : ∀ k ∈ T, L < (S.filter (fun i => E i k)).card
      · refine ⟨S,T,Subset.rfl,Subset.rfl,?_,?_,hS,hT⟩
        · by_contra! he; simp [he] at h
        · by_contra! he; simp [he] at h
      push Not at hT
      obtain ⟨k,hk,hsmall⟩ := hT
      rw [Nat.add_comm S.card, edge_swap] at h
      have h' := prune_left (E:=fun k i => E i k) h hk hsmall
      rw [Nat.add_comm (T.erase k).card, edge_swap] at h'
      obtain ⟨A,B,ha,hb,rest⟩ := ih _ (by
        rw [← n]
        exact Nat.add_lt_add_left (card_erase_lt_of_mem hk) _) S (T.erase k) h' rfl
      exact ⟨A,B,ha,hb.trans (erase_subset _ _),rest⟩
    push Not at hS
    obtain ⟨i,hi,hsmall⟩ := hS
    obtain ⟨A,B,ha,hb,rest⟩ := ih _ (by
      rw [← n]
      exact Nat.add_lt_add_right (card_erase_lt_of_mem hi) _) (S.erase i) T
        (prune_left h hi hsmall) rfl
    exact ⟨A,B,ha.trans (erase_subset _ _),hb,rest⟩

#print axioms dense
end SmoothEnergy.Inc

/-! Selecting a squarefree modulus coprime to the first coordinate, and
bounding the exceptional quadruples by finite sums over smooth divisors. -/
set_option autoImplicit false
namespace SmoothEnergy
open Finset

theorem exists_squarefree_divisor {X y Q G a d : ℕ} (ha : 0 < a) (hd : d ∈ sm X y)
    (hQ : 0 < Q) (hy : 0 < y) (hbig : Q * G * G^2 < d) (hg : a.gcd d ≤ G)
    (hsq : ∀ t : ℕ, t^2 ∣ d → t ≤ G) :
    ∃ q ∈ sm (Q*y) y, Q ≤ q ∧ q ∣ d ∧ Squarefree q ∧ a.Coprime q := by
  obtain ⟨t,s,he,hs⟩ := exists_sq_mul_squarefree d
  have hsd : s ∣ d := he ▸ dvd_mul_left s (t^2)
  have ht : t ≤ G := hsq t ⟨s,he.symm⟩
  let w := s / s.gcd a
  have hw : w ∣ s := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hwd : w ∣ d := hw.trans hsd
  have hga : s.gcd a ≤ G := by
    have hdiv : s.gcd a ∣ a.gcd d :=
      Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans hsd)
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) hdiv).trans hg
  have hQw : Q ≤ w := by
    by_contra! h
    apply hbig.not_ge
    calc
      d = w * s.gcd a * t^2 := by
        rw [show w * s.gcd a = s from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),mul_comm,he]
      _ ≤ Q * G * G^2 := Nat.mul_le_mul (Nat.mul_le_mul h.le hga) (Nat.pow_le_pow_left ht 2)
  have hwb := Nat.le_of_dvd (mem_sm.mp hd).1.1 hwd
  obtain ⟨q,hq,hQq,hqw⟩ := exists_smooth_divisor
    (mem_sm_of_dvd hd hwd hwb) hQ hQw hy
  exact ⟨q,hq,hQq,hqw.trans hwd,hs.squarefree_of_dvd (hqw.trans hw),
    (Nat.coprime_div_gcd_of_squarefree hs ha.ne').symm.of_dvd_right hqw⟩

/-- Parameterize by a/u, d/v and b. The equation determines c. -/
private noncomputable def family (X y u v A D : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (sm A y ×ˢ sm D y ×ˢ sm X y).image fun t =>
    (u*t.1,t.2.2,u*t.1+t.2.2-v*t.2.1,v*t.2.1)

private theorem family_card (X y u v A D : ℕ) :
    (family X y u v A D).card ≤ (sm A y).card * (sm D y).card * (sm X y).card := by
  apply card_image_le.trans
  rw [card_product,card_product,mul_assoc]

private theorem mem_family {X y u v A D a b c d : ℕ}
    (ha : a ∈ sm X y) (hb : b ∈ sm X y) (hd : d ∈ sm X y) (he : a+b=c+d)
    (hu : u ∣ a) (hv : v ∣ d) (hA : a/u ≤ A) (hD : d/v ≤ D) :
    (a,b,c,d) ∈ family X y u v A D := by
  refine mem_image.mpr ⟨(a/u,d/v,b),mem_product.mpr ⟨mem_sm_of_dvd ha (Nat.div_dvd_of_dvd hu) hA,
    mem_product.mpr ⟨mem_sm_of_dvd hd (Nat.div_dvd_of_dvd hv) hD,hb⟩⟩,?_⟩
  simp only [Nat.mul_div_cancel' hu,Nat.mul_div_cancel' hv,he,Nat.add_sub_cancel]

theorem count_exceptional {X y A D G : ℕ} {T : Finset (ℕ × ℕ × ℕ × ℕ)}
    (hT : T ⊆ quadruples (sm X y))
    (hbad : ∀ t ∈ T, t.1 ≤ A ∨ t.2.2.2 ≤ D ∨ G < t.1.gcd t.2.2.2 ∨
      ∃ g : ℕ, G < g ∧ g^2 ∣ t.2.2.2) :
    T.card ≤ ((sm A y).card + (sm D y).card) * (sm X y).card^2 +
      ∑ g ∈ (sm X y).filter (G < ·),
        ((sm (X/g) y).card^2 * (sm X y).card + (sm (X/g^2) y).card * (sm X y).card^2) := by
  let tail := fun g => family X y g g (X/g) (X/g) ∪ family X y 1 (g^2) X (X/g^2)
  have hs : T ⊆ (family X y 1 1 A X ∪ family X y 1 1 X D) ∪
      ((sm X y).filter (G < ·)).biUnion tail := by
    rintro ⟨a,b,c,d⟩ ht
    have h := hT ht
    simp only [quadruples,mem_filter,mem_product] at h
    obtain ⟨⟨ha,hb,_,hd⟩,he⟩ := h
    have hax := (mem_sm.mp ha).1.2
    have hdx := (mem_sm.mp hd).1.2
    have hindex (g : ℕ) (hg : G < g) (hgd : g ∣ d) : g ∈ (sm X y).filter (G < ·) :=
      mem_filter.mpr ⟨mem_sm_of_dvd hd hgd
        ((Nat.le_of_dvd (mem_sm.mp hd).1.1 hgd).trans hdx),hg⟩
    rw [mem_union,mem_union]
    rcases hbad _ ht with h | h | h | ⟨g,hg,hgd⟩
    · exact Or.inl (Or.inl (mem_family ha hb hd he (one_dvd _) (one_dvd _)
        (by rw [Nat.div_one]; exact h) (by rw [Nat.div_one]; exact hdx)))
    · exact Or.inl (Or.inr (mem_family ha hb hd he (one_dvd _) (one_dvd _)
        (by rw [Nat.div_one]; exact hax) (by rw [Nat.div_one]; exact h)))
    · exact Or.inr (mem_biUnion.mpr ⟨a.gcd d,hindex _ h (Nat.gcd_dvd_right _ _),
        mem_union.mpr (Or.inl (mem_family ha hb hd he (Nat.gcd_dvd_left _ _)
         (Nat.gcd_dvd_right _ _) (Nat.div_le_div_right hax) (Nat.div_le_div_right hdx)))⟩)
    · have hg' : g ∣ d := (dvd_pow_self g (by decide : 2 ≠ 0)).trans hgd
      exact Or.inr (mem_biUnion.mpr ⟨g,hindex _ hg hg',
        mem_union.mpr (Or.inr (mem_family ha hb hd he (one_dvd _) hgd
          (by rw [Nat.div_one]; exact hax) (Nat.div_le_div_right hdx)))⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · refine (card_union_le _ _).trans ((add_le_add (family_card ..) (family_card ..)).trans ?_)
    exact le_of_eq (by ring)
  · refine card_biUnion_le.trans (sum_le_sum fun g _ => ?_)
    refine (card_union_le _ _).trans ((add_le_add (family_card ..) (family_card ..)).trans ?_)
    exact le_of_eq (by ring)

#print axioms exists_squarefree_divisor
#print axioms count_exceptional
end SmoothEnergy

/-! Cover the nonexceptional quadruples by a union over squarefree moduli. -/
set_option autoImplicit false
namespace SmoothEnergy
open Finset

def admissible (U V B C : Finset ℕ) (q : ℕ) :=
  (U ×ˢ V ×ˢ B ×ˢ C).filter fun t =>
    (t.1*t.2.1 + t.2.2.1 ≡ t.2.2.2 [MOD q]) ∧ t.1.Coprime q ∧ t.2.1.Coprime q

open scoped Classical in
noncomputable def sfmods (Q y : ℕ) := (moduli Q y).filter Squarefree

/-- Each nonexceptional quadruple gives at least one admissible tuple.
An admissible tuple determines the original quadruple without remembering q. -/
theorem squarefree_cover {X y A Q G : ℕ} (hA : 0 < A) (hQ : 0 < Q) (hy : 0 < y) :
    (quadruples (sm X y)).card ≤
      ((sm (A*y) y).card + (sm (Q*G*G^2) y).card) * (sm X y).card^2 +
      (∑ g ∈ (sm X y).filter (G < ·),
        ((sm (X/g) y).card^2 * (sm X y).card + (sm (X/g^2) y).card * (sm X y).card^2)) +
      ((sfmods Q y).biUnion (admissible (sm (A*y) y) (sm (X/A) y) (sm X y) (sm X y))).card := by
  classical
  let S := sm X y
  let W := (sfmods Q y).biUnion (admissible (sm (A*y) y) (sm (X/A) y) S S)
  let recover := fun t : ℕ × ℕ × ℕ × ℕ =>
    (t.1*t.2.1,t.2.2.1,t.2.2.2,t.1*t.2.1+t.2.2.1-t.2.2.2)
  let T := quadruples S \ W.image recover
  have hc : quadruples S ⊆ T ∪ W.image recover := by
    intro t ht
    by_cases hi : t ∈ W.image recover
    · exact mem_union.mpr (Or.inr hi)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ht,hi⟩))
  refine (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add (count_exceptional (show T ⊆ quadruples S from sdiff_subset) ?_) card_image_le))
  rintro ⟨a,b,c,d⟩ ht
  obtain ⟨h,hn⟩ := mem_sdiff.mp ht
  simp only [quadruples,mem_filter,mem_product] at h
  obtain ⟨⟨ha,hb,hc,hd⟩,he⟩ := h
  change a ≤ A*y ∨ d ≤ Q*G*G^2 ∨ G < a.gcd d ∨ ∃ g : ℕ, G < g ∧ g^2 ∣ d
  by_contra! hbad
  obtain ⟨hbig,hdb,hg,hs⟩ := hbad
  obtain ⟨q,hq,hQq,hqd,hsq,hcop⟩ := exists_squarefree_divisor
    (mem_sm.mp ha).1.1 hd hQ hy hdb hg
    (fun t ht => le_of_not_gt (fun hgt => hs t hgt ht))
  have hAa := (Nat.le_mul_of_pos_right A hy).trans hbig.le
  obtain ⟨u,hu,hAu,hua⟩ := exists_smooth_divisor ha hA hAa hy
  let v := a/u
  have hvd : v ∣ a := Nat.div_dvd_of_dvd hua
  have huv : u*v = a := Nat.mul_div_cancel' hua
  have hv : v ∈ sm (X/A) y :=
    mem_sm_of_dvd ha hvd ((Nat.div_le_div_right (mem_sm.mp ha).1.2).trans
      (Nat.div_le_div_left hAu hA))
  have hmod : u*v+b ≡ c [MOD q] := by
    rw [huv,he]
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hqd).add_left c
  apply hn
  refine mem_image.mpr ⟨(u,v,b,c),mem_biUnion.mpr ⟨q,?_,?_⟩,?_⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hQq⟩,hsq⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,mem_product.mpr ⟨hb,hc⟩⟩⟩,
      hmod,hcop.of_dvd_left hua,hcop.of_dvd_left hvd⟩
  · simp only [recover,huv,he,Nat.add_sub_cancel_left]

#print axioms squarefree_cover
end SmoothEnergy

set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset
open scoped Classical
noncomputable section
/-- Retain the elements invertible modulo q. -/
def units (H : Finset ℕ) (q : ℕ) : Finset ℕ := H.filter fun x => x.Coprime q

end
end SmoothEnergy.Tree

/-! Cost of the large-gcd and large-square exceptions in the squarefree cover. -/
set_option autoImplicit false
namespace SmoothEnergy
open Finset

theorem tail_cost {X y G : ℕ} {E α : ℝ} (hα : 0 < α) (hG : 0 < G) (hX : 0 < X) (hE : 0 < E)
    (hcard : ∀ Z : ℕ, Z ≤ X → ((sm Z y).card : ℝ) ≤ (Z : ℝ)^α * E)
    (hsum : ∑ g ∈ sm X y, (g : ℝ)^(-α) ≤ E) :
    ((∑ g ∈ (sm X y).filter (G < ·),
        ((sm (X/g) y).card^2 * (sm X y).card +
         (sm (X/g^2) y).card * (sm X y).card^2) : ℕ) : ℝ) ≤
      2 * ((X : ℝ)^α * E)^3 * (G : ℝ)^(-α) * E := by
  let m := (X : ℝ)^α * E
  let w := fun g : ℕ => (g : ℝ)^(-α)
  have hm : 0 < m := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) _) hE
  have hw (g : ℕ) : 0 ≤ w g := Real.rpow_nonneg (Nat.cast_nonneg g) _
  have hn : ((sm X y).card : ℝ) ≤ m := hcard X le_rfl
  have hdiv (d : ℕ) : ((sm (X/d) y).card : ℝ) ≤ m * w d := by
    refine (hcard (X/d) (Nat.div_le_self X d)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) Nat.cast_div_le hα.le) hE.le).trans_eq ?_
    unfold m w
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
      div_eq_mul_inv,mul_right_comm]
  have hsmall : (∑ g ∈ (sm X y).filter (G < ·), w g) ≤ E :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun g _ _ => hw g)).trans hsum
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsmall
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hm.le 3)) (hw G)))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro g hg
  have hweight : w g ≤ w G := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hG)
    (Nat.cast_le.mpr (mem_filter.mp hg).2.le) (neg_nonpos.mpr hα.le)
  have hsq : w (g^2) = w g ^ 2 := by
    unfold w
    rw [Nat.cast_pow,Real.rpow_pow_comm (Nat.cast_nonneg _)]
  have hdiv2 : ((sm (X/g^2) y).card : ℝ) ≤ m * w g ^ 2 := by
    rw [← hsq]
    exact hdiv _
  push_cast
  calc
    _ ≤ (m * w g)^2 * m + m * w g ^ 2 * m^2 := by
      have hg' := hdiv g
      gcongr
    _ = 2 * m^3 * w g * w g := by ring
    _ ≤ 2 * m^3 * w G * w g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (by positivity)) (hw g)

#print axioms tail_cost
end SmoothEnergy

set_option autoImplicit false
namespace SmoothEnergy
open Filter Topology

noncomputable def energy (X y : ℕ) : ℝ := (quadruples (sm X y)).card

variable {ι : Type} {l : Filter ι} {X A Q J : ι → ℕ} {K L : ι → ℝ} {k a r j e : ℝ} {d : ℕ}

theorem Rate.sum {f g : ι → ℝ} (hf : Rate l X f a) (hg : Rate l X g r) :
    Rate l X (fun i => f i + g i) (max a r) := by
  rcases le_total r a with h|h
  · rw [max_eq_left h]
    exact hf.plus hg h
  rw [max_eq_right h]
  exact (hg.plus hf h).congr (Eventually.of_forall fun _ => add_comm _ _)

end SmoothEnergy

set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset Filter
noncomputable section

def AllProducts (L : ℕ → ℝ) (D b : ℝ) : Prop :=
  ∀ q : ℕ, Squarefree q → (2:ℝ)^(q.primeFactors.toList.length * 4) *
    (q.primeFactors.toList.map L).prod ≤ D * (q:ℝ)^b

end
end SmoothEnergy.Tree

namespace SmoothEnergy.Prime
open Finset
variable {p : ℕ} [Fact p.Prime] {X Y Z W : Finset (ZMod p)}

/-- The sum counts ordered quadruples satisfying xy+z=w.
The omitted coordinate is z, uniquely determined as w−xy. -/
def incidences (X Y Z W : Finset (ZMod p)) : ℕ :=
  ∑ w ∈ W, ∑ x ∈ X, #{y ∈ Y | w - x*y ∈ Z}

private theorem shifted_count (m : ZMod p) (A Z : Finset (ZMod p)) :
    (∑ w ∈ A, if w - m ∈ Z then 1 else 0 : ℕ) =
    ∑ z ∈ Z, if m + z ∈ A then 1 else 0 := by
  simp only [sum_boole,Nat.cast_id]
  refine card_bij (fun w _ => w-m) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw,hz⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hz,by simpa only [add_sub_cancel] using hw⟩
  · intro a _ b _ h
    exact sub_left_inj.mp h
  · intro z hz
    obtain ⟨hz,ha⟩ := mem_filter.mp hz
    exact ⟨m+z,mem_filter.mpr ⟨ha,by simpa using hz⟩,by simp⟩

theorem incidences_eq (X Y Z A : Finset (ZMod p)) :
    incidences X Y Z A = ∑ z ∈ Z, ∑ x ∈ X, #{y ∈ Y | x*y+z ∈ A} := by
  have hh (P : ZMod p → Prop) [DecidablePred P] :
      #(Y.filter P) = ∑ y ∈ Y, if P y then 1 else 0 := by simp
  unfold incidences
  simp_rw [hh]
  rw [sum_comm,sum_comm (s := Z)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,sum_comm (s := Z)]
  exact sum_congr rfl fun y _ => shifted_count (x*y) A Z

end SmoothEnergy.Prime

/-! From prime incidence estimates to the product over a squarefree modulus. -/

set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset Filter

/-- Any positive exponent absorbs the four projection losses at large primes.
The distinct small primes cost a constant. -/
theorem prime_product_le_slack {L : ℕ → ℝ} {b ε : ℝ} (hε : 0 < ε) (hL : ∀ p, 0 ≤ L p)
    (hlarge : ∀ᶠ p : ℕ in atTop, p.Prime → L p ≤ (p : ℝ)^b) :
    ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, Squarefree q →
      (2 : ℝ)^(q.primeFactors.toList.length * 4) * (q.primeFactors.toList.map L).prod ≤
        D * (q : ℝ)^(b+ε) := by
  have ht : Tendsto (fun p : ℕ => (p : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hlarge.and (ht.eventually (eventually_ge_atTop (2^4 : ℝ))))
  let C (p : ℕ) := max 1 (2^4 * L p / (p : ℝ)^(b+ε))
  have hC (p : ℕ) : 1 ≤ C p := le_max_left _ _
  have hp (p : ℕ) (h : p.Prime) :
      2^4 * L p ≤ (if p < N then C p else 1) * (p : ℝ)^(b+ε) := by
    have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr h.pos
    split
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hp₀ _)).mp (le_max_right _ _)
    · rename_i hge
      obtain ⟨hl,h₂⟩ := hN p (le_of_not_gt hge)
      refine (mul_le_mul h₂ (hl h) (hL p) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hp₀, one_mul, add_comm ε b]
  refine ⟨∏ p ∈ range N, C p, prod_pos (fun p _ => zero_lt_one.trans_le (hC p)), ?_⟩
  intro q hq
  have hprod : (∏ p ∈ q.primeFactors, (p : ℝ)) = q := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]
  have hsub : {p ∈ q.primeFactors | p < N} ⊆ range N :=
    fun _ hh => mem_range.mpr (mem_filter.mp hh).2
  calc
    _ = ∏ p ∈ q.primeFactors, 2^4 * L p := by
      rw [prod_mul_distrib, prod_const, prod_map_toList, length_toList,
        Nat.mul_comm _ 4, pow_mul]
    _ ≤ ∏ p ∈ q.primeFactors, (if p < N then C p else 1) * (p : ℝ)^(b+ε) :=
      prod_le_prod₀ (fun p _ => mul_nonneg (by positivity) (hL p))
        (fun p h => hp p (Nat.prime_of_mem_primeFactors h))
    _ = (∏ p ∈ q.primeFactors with p < N, C p) * (q : ℝ)^(b+ε) := by
      rw [prod_mul_distrib, ← prod_filter, Real.finsetProd_rpow _ _ (fun _ _ => by positivity),
        hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right (prod_le_prod_of_subset_of_one_le₀ hsub
      (fun p _ => zero_le_one.trans (hC p)) (fun p _ _ => hC p)) (by positivity)

private theorem cast_inj {p : ℕ} {A : Finset ℕ} (h : A ⊆ range p) :
    Set.InjOn (fun i : ℕ => (i : ZMod p)) A := by
  intro i hi j hj hij
  have hv := congrArg ZMod.val hij
  rwa [ZMod.val_natCast_of_lt (mem_range.mp (h hi)),
    ZMod.val_natCast_of_lt (mem_range.mp (h hj))] at hv

/-- On standard representatives the natural-number sums count exactly
the finite-field incidences, with no multiplicity from reduction. -/
theorem line_sum_eq {p : ℕ} [Fact p.Prime] {A B C D : Finset ℕ}
    (hA : A ⊆ range p) (hB : B ⊆ range p) (hC : C ⊆ range p) (hD : D ⊆ range p) :
    ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, ∑ t ∈ D, line p i j k t =
      (Prime.incidences (A.image fun i : ℕ => (i : ZMod p)) (B.image fun i : ℕ => (i : ZMod p))
        (C.image fun i : ℕ => (i : ZMod p)) (D.image fun i : ℕ => (i : ZMod p)) : ℝ) := by
  rw [Prime.incidences_eq]
  simp only [Nat.cast_sum, sum_image (cast_inj hC), sum_image (cast_inj hA)]
  rw [sum_comm (s := C)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_boole, sum_image (cast_inj hB)]
  refine sum_congr rfl fun j _ => ?_
  let d : ZMod p := (i : ZMod p)*j+k
  calc
    _ = ∑ w ∈ D.image (fun t : ℕ => (t : ZMod p)), if d = w then (1 : ℝ) else 0 := by
      rw [sum_image (cast_inj hD)]
      refine sum_congr rfl fun t _ => ?_
      simp only [line, ← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, d]
    _ = _ := by simp [d]

end SmoothEnergy.Tree

/-!
Power saving for additive energy with an explicit definition of the set being counted.
All quadruples are ordered.
-/

set_option autoImplicit false
namespace SmoothEnergy
open Filter Finset
open scoped Classical

noncomputable def smoothSet (x K : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → (p:ℝ) ≤ Real.log x ^ K

theorem exact_cut {x : ℝ} (hx : 1 < x) (K : ℝ) :
    smoothSet x K = sm ⌊x⌋₊ ⌊Real.log x ^ K⌋₊ := by
  ext n
  simp only [smoothSet, mem_filter, mem_Icc, mem_sm,
    Nat.le_floor_iff (Real.rpow_pos_of_pos (Real.log_pos hx) K).le]

end SmoothEnergy

/-! Statement audit against the two independent Mathlib definitions.
The prime cutoff in smoothNumbersUpTo is strict. The height cutoff is inclusive. -/
set_option autoImplicit false
namespace SmoothEnergy
open Filter Finset

theorem set_mathlib (X y : ℕ) : sm X y = Nat.smoothNumbersUpTo X (y+1) := by
  ext n
  rw [mem_sm,Nat.mem_smoothNumbersUpTo]
  constructor
  · rintro ⟨⟨_,hx⟩,hp⟩
    exact ⟨hx,Nat.mem_smoothNumbers'.mpr (fun p h hd => Nat.lt_succ_of_le (hp p h hd))⟩
  rintro ⟨hx,hs⟩
  exact ⟨⟨Nat.pos_of_ne_zero (Nat.mem_smoothNumbers.mp hs).1,hx⟩,
    fun p h hd => Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp hs p h hd)⟩

theorem count_mathlib (S : Finset ℕ) :
    (quadruples S).card = Finset.addEnergy S S := by
  unfold quadruples Finset.addEnergy
  refine Finset.card_bij (fun p _ => ((p.1,p.2.2.1),p.2.1,p.2.2.2)) ?_ ?_ ?_
  · rintro ⟨a,b,c,d⟩ hp
    simp only [mem_filter,mem_product] at hp ⊢
    tauto
  · rintro ⟨a,b,c,d⟩ _ ⟨w,x,y,z⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    tauto
  rintro ⟨⟨a,c⟩,b,d⟩ hp
  refine ⟨(a,b,c,d),?_,rfl⟩
  simp only [mem_filter,mem_product] at hp ⊢
  tauto

end SmoothEnergy

/-! Line parameters over the rational function field. The first two low
coefficients recover two grid coordinates before clearing the common denominator.
Only the second family needs the bound on affine subfamilies. -/
set_option autoImplicit false
namespace SmoothEnergy.Inc
open Finset Polynomial
variable {F : Type*} [Field F]
private noncomputable def den (n : ℕ) (u : F) : F[X] := 1 + X^n * C u

private noncomputable def num (l : ℕ) (i : F × F × F) : F[X] :=
  C i.2.1 + X * C i.1 + X^l * C i.2.2

private noncomputable def coord (n l : ℕ) (i : F × F × F) : RatFunc F :=
  algebraMap F[X] (RatFunc F) (num l i) / algebraMap F[X] (RatFunc F) (den n i.1)

private theorem den_ne {n : ℕ} (hn : 1 < n) (u : F) : den n u ≠ 0 := by
  intro h
  have h0 : 0 ≠ n := (lt_trans Nat.zero_lt_one hn).ne
  have hcoeff := congrArg (fun p : F[X] => p.coeff 0) h
  simp [den,h0] at hcoeff

private theorem coord_low {n k : ℕ} (hk : k < n) (P : F[X]) (u : F) :
    (P * den n u).coeff k = P.coeff k := by
  rw [den,mul_add,mul_one,mul_comm P, mul_assoc,coeff_add,coeff_X_pow_mul',ite_eq_right hk.not_ge,add_zero]

private theorem coord_inj {n l : ℕ} (hn : 1 < n) (hl : 1 < l) :
    Function.Injective (coord (F:=F) n l) := by
  rintro ⟨u,v,z⟩ ⟨u',v',z'⟩ h
  unfold coord at h
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (den_ne hn _))
    (RatFunc.algebraMap_ne_zero (den_ne hn _)), ← map_mul, ← map_mul,
    (RatFunc.algebraMap_injective F).eq_iff] at h
  have h0 := congrArg (fun p : F[X] => p.coeff 0) h
  have h1 := congrArg (fun p : F[X] => p.coeff 1) h
  have h0n := lt_trans Nat.zero_lt_one hn
  have h0l := lt_trans Nat.zero_lt_one hl
  simp only [coord_low h0n, num, coeff_add, coeff_X_mul_zero,
    coeff_X_pow_mul', ite_eq_right h0l.not_ge,coeff_C_zero,add_zero] at h0
  simp only [coord_low hn, num, coeff_add, coeff_X_mul, coeff_X_pow_mul', ite_eq_right hl.not_ge,
    coeff_C, ite_eq_right one_ne_zero, ite_true, add_zero, zero_add] at h1
  subst v'
  subst u'
  have he := mul_right_cancel₀ (den_ne hn u) h
  simp only [num, add_right_inj, mul_right_inj' (pow_ne_zero l (X_ne_zero : (X : F[X]) ≠ 0)),
    C_injective.eq_iff] at he
  exact Prod.ext rfl (Prod.ext rfl he)

private noncomputable def denom (n : ℕ) (u : F) : RatFunc F :=
  1 + RatFunc.X^n * RatFunc.C u

private theorem denom_ne {n : ℕ} (hn : 1 < n) (u : F) : denom n u ≠ 0 := by
  simpa only [den, map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    denom] using RatFunc.algebraMap_ne_zero (den_ne hn u)

private theorem coord_eq (n l : ℕ) (i : F × F × F) :
    coord n l i =
      (RatFunc.C i.2.1 + RatFunc.X * RatFunc.C i.1 + RatFunc.X^l * RatFunc.C i.2.2) /
      denom n i.1 := by
  simp only [coord,num,den,map_add,map_mul,map_pow,map_one,RatFunc.algebraMap_C,
    RatFunc.algebraMap_X,denom]

private noncomputable def slope (n : ℕ) (i : F × F × F) : RatFunc F :=
  RatFunc.C i.1 / denom n i.1

private noncomputable def shift (n : ℕ) (i : F × F × F) : RatFunc F :=
  RatFunc.C i.2.2 / denom n i.1

private theorem crossing (i k : F × F × F) :
    slope 3 i * coord 2 3 k + shift 3 i = slope 2 k * coord 3 2 i + shift 2 k ↔
    i.1 * k.2.1 + i.2.2 = k.1 * i.2.1 + k.2.2 := by
  rw [← (RatFunc.C_injective (K:=F)).eq_iff, map_add, map_add, map_mul, map_mul,
    coord_eq, coord_eq, slope, shift, slope, shift]
  have hp := denom_ne (show 1 < 3 by decide) i.1
  have hq := denom_ne (show 1 < 2 by decide) k.1
  field_simp
  unfold denom
  constructor <;> intro h <;> linear_combination h

private theorem slope_eq {i k : F × F × F} (h : slope 2 i = slope 2 k) : i.1 = k.1 := by
  apply RatFunc.C_injective
  rw [slope,slope,div_eq_div_iff (denom_ne (show 1 < 2 by decide) _)
    (denom_ne (show 1 < 2 by decide) _)] at h
  unfold denom at h
  linear_combination h

private theorem shift_eq {i k : F × F × F} (hu : i.1 = k.1)
    (h : shift 2 i = shift 2 k) : i.2.2 = k.2.2 := by
  apply RatFunc.C_injective
  rw [shift,shift,hu,div_eq_div_iff (denom_ne (show 1 < 2 by decide) _)
    (denom_ne (show 1 < 2 by decide) _)] at h
  exact mul_right_cancel₀ (denom_ne (show 1 < 2 by decide) _) h

/-- Along an affine family in w, either the slope identifies the line, the
intercept identifies it at fixed slope, or the remaining grid coordinate does. -/
private theorem grid_bound {m : ℕ} {U V B : Finset F} (hu : U.card ≤ m) (hv : V.card ≤ m)
    (hb : B.card ≤ m) (T : Finset (F × F × F)) (ht : T ⊆ U ×ˢ V ×ˢ B)
    (a c d e : RatFunc F) (hs : ∀ k ∈ T, slope 2 k = a * coord 2 3 k + c)
    (hj : ∀ k ∈ T, shift 2 k = d * coord 2 3 k + e) : T.card ≤ m := by
  have hi := coord_inj (F:=F) (show 1 < 2 by decide) (show 1 < 3 by decide)
  by_cases ha : a = 0
  · have hu' {i k} (hi' : i ∈ T) (hk' : k ∈ T) : i.1 = k.1 := by
      apply slope_eq
      rw [hs i hi', hs k hk',ha,zero_mul,zero_mul]
    by_cases hd : d = 0
    · refine le_trans (card_le_card_of_injOn (fun i => i.2.1) ?_ ?_) hv
      · intro i hi'
        exact (mem_product.mp (mem_product.mp (ht hi')).2).1
      intro i hi' k hk' heq
      have h₁ := hu' hi' hk'
      refine Prod.ext h₁ (Prod.ext heq (shift_eq h₁ ?_))
      rw [hj i hi', hj k hk',hd,zero_mul,zero_mul]
    · refine le_trans (card_le_card_of_injOn (fun i => i.2.2) ?_ ?_) hb
      · intro i hi'
        exact (mem_product.mp (mem_product.mp (ht hi')).2).2
      intro i hi' k hk' heq
      change i.2.2 = k.2.2 at heq
      apply hi
      apply mul_left_cancel₀ hd
      apply add_right_cancel (b:=e)
      rw [← hj i hi', ← hj k hk',shift,shift,hu' hi' hk',heq]
  · refine le_trans (card_le_card_of_injOn (fun i => i.1) ?_ ?_) hu
    · intro i hi'
      exact (mem_product.mp (ht hi')).1
    intro i hi' k hk' heq
    change i.1 = k.1 at heq
    apply hi
    apply mul_left_cancel₀ ha
    apply add_right_cancel (b:=c)
    rw [← hs i hi', ← hs k hk',slope,slope,heq]

/-- Encode uv+b = u'v'+b' by crossing a line from (u,v',b) with a line
from (u',v,b'). The two fixed coordinates r,w separate all input triples. -/
theorem coords {p m : ℕ} [Fact p.Prime] (U V B : Finset (ZMod p))
    (hu : U.card ≤ m) (hv : V.card ≤ m) (hb : B.card ≤ m) :
    ∃ (r s h w b j : (ZMod p × ZMod p × ZMod p) → RatFunc (ZMod p)),
      Set.InjOn r ↑(U ×ˢ V ×ˢ B) ∧ Set.InjOn w ↑(U ×ˢ V ×ˢ B) ∧
      (∀ i k, s i * w k + h i = b k * r i + j k ↔
        i.1 * k.2.1 + i.2.2 = k.1 * i.2.1 + k.2.2) ∧
      ∀ (T : Finset (ZMod p × ZMod p × ZMod p)), T ⊆ U ×ˢ V ×ˢ B →
        ∀ a c d e : RatFunc (ZMod p), (∀ k ∈ T, b k = a * w k + c) →
          (∀ k ∈ T, j k = d * w k + e) → T.card ≤ m :=
  ⟨coord 3 2, slope 3, shift 3, coord 2 3, slope 2, shift 2,
    (coord_inj (by decide) (by decide)).injOn, (coord_inj (by decide) (by decide)).injOn,
    crossing,grid_bound hu hv hb⟩

#print axioms coords

end SmoothEnergy.Inc

/-! Cauchy–Schwarz followed by exchanging the two V-coordinates of a collision. -/
set_option autoImplicit false
namespace SmoothEnergy.Inc
open Finset

private theorem cauchy_collisions {α β : Type*} [DecidableEq β]
    (S : Finset α) (C : Finset β) (f : α → β) :
    #{i ∈ S | f i ∈ C} ^ 2 ≤ C.card * ∑ i ∈ S, #{k ∈ S | f i = f k} := by
  let r (c : β) := #{i ∈ S | f i = c}
  calc
    _ = (∑ c ∈ C, r c) ^ 2 := by
      rw [← sum_card_fiberwise_eq_card_filter]
    _ ≤ C.card * ∑ c ∈ C, (r c)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℕ)) r
    _ ≤ _ := by
      refine Nat.mul_le_mul_left _ ?_
      calc
        _ = ∑ c ∈ C, ∑ i ∈ S, if f i = c then r c else 0 := by
          simp only [← sum_filter,sum_const,smul_eq_mul,sq,r]
        _ ≤ _ := by
          rw [sum_comm]
          refine sum_le_sum (fun i _ => ?_)
          rw [sum_ite_eq]
          split
          · simp only [r,eq_comm (a:=f i),le_refl]
          · exact Nat.zero_le _

theorem collision_bound {p : ℕ} [Fact p.Prime] (U V B C : Finset (ZMod p)) :
    (SmoothEnergy.Prime.incidences U V B C)^2 ≤ C.card *
      (∑ i ∈ U ×ˢ V ×ˢ B, ((U ×ˢ V ×ˢ B).filter fun k =>
        i.1 * k.2.1 + i.2.2 = k.1 * i.2.1 + k.2.2).card) := by
  let f (i : ZMod p × ZMod p × ZMod p) := i.1 * i.2.1 + i.2.2
  have he : SmoothEnergy.Prime.incidences U V B C =
      #{i ∈ U ×ˢ V ×ˢ B | f i ∈ C} := by
    rw [Prime.incidences_eq]
    simp only [card_filter,sum_product,f]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  rw [he]
  refine (cauchy_collisions _ C f).trans_eq ?_
  congr 1
  simp only [card_filter,sum_product,f]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u' _ => ?_
  rw [sum_comm]

#print axioms collision_bound
end SmoothEnergy.Inc

/-! Reduction of the collision bound to a geometric obstruction. -/
set_option autoImplicit false
namespace SmoothEnergy.Inc
open Finset

def NoDense : Prop :=
  ∀ {K ι : Type} [Field K] [Infinite K] [DecidableEq K] {p d m : ℕ} [CharP K p]
    (S T : Finset ι) (r s h w b j : ι → K), T.Nonempty → 4*S.card ≤ d^2 → 3*d+1 < p →
    Set.InjOn r ↑S → Set.InjOn w ↑T →
    (∀ (Z : Finset ι), Z ⊆ T → ∀ a c f g : K, (∀ k ∈ Z, b k = a*w k+c) →
      (∀ k ∈ Z, j k = f*w k+g) → Z.card ≤ m) →
    (∀ i ∈ S, 12*d+m < (T.filter fun k => s i*w k+h i=b k*r i+j k).card) →
    (∀ k ∈ T, 12*d+m < (S.filter fun i => s i*w k+h i=b k*r i+j k).card) → False

end SmoothEnergy.Inc

/-! Affine restrictions of trivariate polynomials. -/
set_option autoImplicit false
noncomputable section
namespace SmoothEnergy.Inc
open Polynomial
variable {K : Type} [Field K]

def resX (r s h : K) : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![X, C r, C s * X + C h]

def resY (w b j : K) : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![C w, X, C b * X + C j]

theorem degree_line (v : Fin 3 → Polynomial K) (hv : ∀ i, (v i).natDegree ≤ 1)
    (F : MvPolynomial (Fin 3) K) :
    (MvPolynomial.aeval v F).natDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial,algebraMap_eq]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum ?_).trans (MvPolynomial.le_totalDegree hm))
  intro i _
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hv i)).trans (Nat.mul_one _).le)

theorem affine_deg (s h : K) : (C s * X + C h).natDegree ≤ 1 :=
  natDegree_add_le _ _ |>.trans (max_le
    (natDegree_mul_le.trans (by simp)) (by simp))

theorem degreeX (r s h : K) (F : MvPolynomial (Fin 3) K) :
    (resX r s h F).natDegree ≤ F.totalDegree := by
  apply degree_line
  intro i
  fin_cases i <;> simp
  exact natDegree_mul_le.trans (by simp)

theorem evalX (r s h w : K) (F : MvPolynomial (Fin 3) K) :
    eval w (resX r s h F) = MvPolynomial.eval ![w,r,s*w+h] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [resX]
  | add p q hp hq => simp only [map_add,eval_add,hp,hq]
  | mul_X p n hp =>
    rw [map_mul,eval_mul,hp,map_mul,MvPolynomial.eval_X]
    fin_cases n <;> simp [resX]

theorem degreeY (w b j : K) (F : MvPolynomial (Fin 3) K) :
    (resY w b j F).natDegree ≤ F.totalDegree := by
  apply degree_line
  intro i
  fin_cases i <;> simp
  exact natDegree_mul_le.trans (by simp)

theorem evalY (w b j r : K) (F : MvPolynomial (Fin 3) K) :
    eval r (resY w b j F) = MvPolynomial.eval ![w,r,b*r+j] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [resY]
  | add p q hp hq => simp only [map_add,eval_add,hp,hq]
  | mul_X p n hp =>
    rw [map_mul,eval_mul,hp,map_mul,MvPolynomial.eval_X]
    fin_cases n <;> simp [resY]

end SmoothEnergy.Inc

end

/-! Partial derivatives of total degree below the characteristic. -/
set_option autoImplicit false
namespace SmoothEnergy.Inc
open MvPolynomial
variable {K : Type} [Field K]

private theorem pdMonomialDegree (i : Fin 3) (F : MvPolynomial (Fin 3) K)
    (m : Fin 3 →₀ ℕ) (hm : m ∈ (pderiv i F).support) :
    (m.sum fun _ n => n) < F.totalDegree := by
  have hm' : m + Finsupp.single i 1 ∈ F.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have h := le_totalDegree hm'
  rw [Finsupp.sum_add_index (by intros; rfl) (by intros; rfl),
      Finsupp.sum_single_index (by rfl)] at h
  exact h

/-- A nonzero partial derivative has strictly smaller total degree. -/
theorem degpd_lt (i : Fin 3) (F : MvPolynomial (Fin 3) K) (hn : pderiv i F ≠ 0) :
    (pderiv i F).totalDegree < F.totalDegree := by
  have hpos : 0 < F.totalDegree := by
    obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hn)
    exact (Nat.zero_le _).trans_lt (pdMonomialDegree i F m hm)
  rw [totalDegree, Finset.sup_lt_iff hpos]
  exact pdMonomialDegree i F

theorem degpd (i : Fin 3) (F : MvPolynomial (Fin 3) K) :
    (pderiv i F).totalDegree ≤ F.totalDegree := by
  by_cases hn : pderiv i F = 0
  · rw [hn, totalDegree_zero]; exact Nat.zero_le _
  exact (degpd_lt i F hn).le

theorem not_mem_vars_of_pd_eq_zero {p : ℕ} [CharP K p] (i : Fin 3)
    (F : MvPolynomial (Fin 3) K) (hdeg : F.totalDegree < p) (h : pderiv i F = 0) :
    i ∉ F.vars := by
  intro hi
  obtain ⟨m,hm,hi'⟩ := (mem_vars_iff_mem_support _).mp hi
  have hmi : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi')
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hmi
  have hchar : (m i : K) ≠ 0 := fun hz =>
    (lt_of_le_of_lt (degreeOf_le_iff.mp (degreeOf_le_totalDegree F i) m hm) hdeg).not_ge
      (Nat.le_of_dvd hmi ((CharP.cast_eq_zero_iff K p _).mp hz))
  have hpd := coeff_pderiv (i:=i) F (m - Finsupp.single i 1)
  rw [h,AddMonoidAlgebra.coeff_zero,tsub_add_cancel_of_le hle,Finsupp.tsub_apply,
    Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel hmi] at hpd
  exact (mul_ne_zero (mem_support_iff.mp hm) hchar) hpd.symm

end SmoothEnergy.Inc

/-! Tangent slopes along transverse lines. -/
noncomputable section
set_option autoImplicit false
namespace SmoothEnergy.Inc
open MvPolynomial
variable {K : Type} [Field K]
local notation "Tri" => MvPolynomial (Fin 3) K

def dir (i : Fin 3) (s : K) (F : Tri) : Tri :=
  pderiv i F + C s * pderiv 2 F

theorem pd_comm (i j : Fin 3) (F : Tri) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  by_cases h : i = j
  · rw [h]
  ext m
  simp [coeff_pderiv,h,Ne.symm h,add_right_comm m]
  ring

theorem dir_comm (i j : Fin 3) (s b : K) (F : Tri) :
    dir i s (dir j b F) = dir j b (dir i s F) := by
  simp only [dir,map_add,pderiv_C_mul]
  rw [pd_comm i j,pd_comm i 2,pd_comm j 2]
  ring

theorem degdir (i : Fin 3) (s : K) (F : Tri) : (dir i s F).totalDegree ≤ F.totalDegree := by
  refine (totalDegree_add _ _).trans (max_le (degpd _ _) ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_C,zero_add]
  exact degpd _ _

theorem derivX (r s h : K) (F : Tri) :
    Polynomial.derivative (resX r s h F) = resX r s h (dir 0 s F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [resX,dir]
  | add f g hf hg => simp only [map_add,hf,hg,dir,map_mul]; ring
  | mul_X f n hf =>
    rw [map_mul, Polynomial.derivative_mul, hf]
    fin_cases n <;> simp [resX,dir,pderiv_X] <;> ring

theorem derivY (r s h : K) (F : Tri) :
    Polynomial.derivative (resY r s h F) = resY r s h (dir 1 s F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [resY,dir]
  | add f g hf hg => simp only [map_add,hf,hg,dir,map_mul]; ring
  | mul_X f n hf =>
    rw [map_mul, Polynomial.derivative_mul, hf]
    fin_cases n <;> simp [resY,dir,pderiv_X] <;> ring

/-- The curvature expression does not depend on the reference slope s. -/
def curv (s : K) (F : Tri) : Tri :=
  (pderiv 2 F)^2 * dir 0 s (dir 0 s F) -
    2 * pderiv 2 F * dir 0 s F * dir 0 s (pderiv 2 F) +
    (dir 0 s F)^2 * pderiv 2 (pderiv 2 F)

theorem curv_eq (s t : K) (F : Tri) : curv s F = curv t F := by
  simp only [curv,dir,map_add,pderiv_C_mul,pd_comm 2 0]
  ring

theorem curv_vanish (r s h t : K) (F : Tri) (hf : resX r s h F = 0) :
    resX r s h (curv t F) = 0 := by
  rw [curv_eq t s,curv]
  simp only [map_add,map_sub,map_mul,map_pow,← derivX,hf]
  simp

theorem dir_mul (i : Fin 3) (s : K) (F G : Tri) :
    dir i s (F*G) = dir i s F * G + F * dir i s G := by
  simp only [dir,pderiv_mul]
  ring

theorem dir_add (i : Fin 3) (s : K) (F G : Tri) :
    dir i s (F+G) = dir i s F + dir i s G := by
  simp only [dir,map_add]
  ring

theorem dir_sub (i : Fin 3) (s : K) (F G : Tri) :
    dir i s (F-G) = dir i s F - dir i s G := by
  simp only [dir,map_sub]
  ring

theorem dir_two (i : Fin 3) (s : K) : dir i s (2 : Tri) = 0 := by
  rw [← one_add_one_eq_two,dir_add]
  simp [dir]

theorem dir_sq (i : Fin 3) (s : K) (F : Tri) : dir i s (F^2) = 2*F*dir i s F := by
  rw [sq,dir_mul]
  ring

theorem cross_identity (r s h b : K) (F : Tri) (hf : resX r s h F = 0) :
    let B := resX r s h (pderiv 2 F)
    let G := resX r s h (dir 1 b F)
    resX r s h (dir 1 b (curv s F)) =
      B^2 * Polynomial.derivative (Polynomial.derivative G) -
        2 * B * Polynomial.derivative G * Polynomial.derivative B := by
  have h1 : resX r s h (dir 0 s F) = 0 := by rw [← derivX,hf,map_zero]
  have h2 : resX r s h (dir 0 s (dir 0 s F)) = 0 := by rw [← derivX,h1,map_zero]
  dsimp only
  simp only [curv,dir_add,dir_sub,dir_mul,dir_sq,dir_two,dir_comm 1 0,
    map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,h1,h2,derivX]
  ring

open Polynomial in
theorem cross_point (r s h w b j : K) (F : Tri) (hf : resX r s h F = 0)
    (hg : resY w b j F = 0) (hh : resY w b j (curv s F) = 0)
    (he : s*w+h=b*r+j) :
    let A := resX r s h (pderiv 1 F)
    let B := resX r s h (pderiv 2 F)
    A.eval w + b * B.eval w = 0 ∧
    Polynomial.eval w (B^2 * derivative (derivative A) - B * derivative (derivative B) * A -
      2 * B * derivative B * derivative A + 2 * (derivative B)^2 * A) = 0 := by
  let A := resX r s h (pderiv 1 F)
  let B := resX r s h (pderiv 2 F)
  have h0 (P : Tri) (hP : resY w b j P = 0) :
      Polynomial.eval w (resX r s h (dir 1 b P)) = 0 := by
    rw [evalX, he, ← evalY, ← derivY, hP,map_zero,Polynomial.eval_zero]
  have hG : resX r s h (dir 1 b F) = A + Polynomial.C b * B := by
    simp only [dir,A,B,map_add,map_mul,resX,MvPolynomial.aeval_C,Polynomial.algebraMap_eq]
  have h1 := h0 F hg
  rw [hG, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h1
  have h2 := h0 _ hh
  rw [cross_identity r s h b F hf,hG] at h2
  change _ ∧ Polynomial.eval w (B^2 * derivative (derivative A) - B * derivative (derivative B) * A -
      2 * B * derivative B * derivative A + 2 * (derivative B)^2 * A) = 0
  refine ⟨h1,?_⟩
  change Polynomial.eval w (B^2 * derivative (derivative (A + Polynomial.C b * B)) -
      2 * B * derivative (A + Polynomial.C b * B) * derivative B) = 0 at h2
  simp only [map_add,derivative_C_mul, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_pow, Polynomial.eval_ofNat] at h2 ⊢
  linear_combination h2 + (2*(Polynomial.eval w (derivative B))^2 -
    B.eval w * Polynomial.eval w (derivative (derivative B))) * h1

section Degrees
open Polynomial

private theorem tripleDeg {n : ℕ} {a b c : Polynomial K}
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n) (hc : c.natDegree ≤ n) :
    (a*b*c).natDegree ≤ 3*n := by
  refine natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add ha hb)) hc).trans ?_)
  omega

private theorem twiceDeg {n : ℕ} {a : Polynomial K} (ha : a.natDegree ≤ n) :
    (2*a).natDegree ≤ n := by
  rw [two_mul]
  exact (natDegree_add_le _ _).trans (max_le ha ha)

theorem curv_degree (w b j s : K) (F : Tri) :
    (resY w b j (curv s F)).natDegree ≤ 3*F.totalDegree := by
  have hP := (degreeY w b j _).trans (degpd 2 F)
  have hQ := (degreeY w b j _).trans (degdir 0 s F)
  have hPP := (degreeY w b j _).trans ((degpd 2 _).trans (degpd 2 F))
  have hPQ := (degreeY w b j _).trans ((degdir 0 s _).trans (degpd 2 F))
  have hQQ := (degreeY w b j _).trans ((degdir 0 s _).trans (degdir 0 s F))
  simp only [curv,map_add,map_sub,map_mul,map_ofNat,sq]
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le (tripleDeg hP hP hQQ)
      (tripleDeg (twiceDeg hP) hQ hPQ))) (tripleDeg hQ hQ hPP))

theorem ode_degree {n : ℕ} (A B : Polynomial K) (ha : A.natDegree ≤ n)
    (hb : B.natDegree ≤ n) :
    (B^2 * derivative (derivative A) - B * derivative (derivative B) * A -
      2 * B * derivative B * derivative A + 2 * (derivative B)^2 * A).natDegree ≤ 3*n := by
  have hf (f : Polynomial K) (h : f.natDegree ≤ n) :
      (derivative f).natDegree ≤ n :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans h)
  have ha' := hf _ ha
  have hb' := hf _ hb
  rw [sq,sq,← mul_assoc 2 (derivative B)]
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le (tripleDeg hb hb (hf _ ha'))
      (tripleDeg hb (hf _ hb') ha))) (tripleDeg (twiceDeg hb) hb' ha')))
      (tripleDeg (twiceDeg hb') hb' ha))
end Degrees

#print axioms cross_point

end SmoothEnergy.Inc

end

/-! Interpolation on a family of parallel projections with distinct ordinates.
A box of side d+1 supplies more coefficients than the restrictions require. -/
set_option autoImplicit false
namespace SmoothEnergy.Inc
open MvPolynomial
variable {K ι : Type} [Field K]

private theorem boxRank (K : Type) [Field K] (d : ℕ) :
    Module.finrank K (restrictDegree (Fin 3) K d) = (d+1)^3 := by
  let A : Set (Fin 3 →₀ ℕ) := {m | ∀ i, m i ≤ d}
  let e : A ≃ (Fin 3 → Fin (d+1)) :=
    { toFun := fun m i => ⟨m.1 i, Nat.lt_succ_of_le (m.2 i)⟩
      invFun := fun f =>
        ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),
          fun i => by simpa using Nat.le_of_lt_succ (f i).isLt⟩
      left_inv := fun m => by ext i; simp
      right_inv := fun f => by ext i; simp }
  let : Fintype A := Fintype.ofEquiv _ e.symm
  change Module.finrank K (restrictSupport K A) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport K A),
    Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private theorem boxDegree (d : ℕ) {F : MvPolynomial (Fin 3) K}
    (h : F ∈ restrictDegree (Fin 3) K d) : F.totalDegree ≤ 3*d := by
  rw [totalDegree,Finset.sup_le_iff]
  intro m hm
  have he := (mem_restrictDegree _ _ _).mp h m hm
  rw [Finsupp.sum_fintype _ _ (by intros; rfl),Fin.sum_univ_three]
  exact (Nat.add_le_add (Nat.add_le_add (he 0) (he 1)) (he 2)).trans_eq (by ring)

/-- Vanishing on one line costs at most 3d+1 linear conditions. -/
private theorem exists_interp {d : ℕ} (S : Finset ι) (r s h : ι → K)
    (hsize : 4*S.card ≤ d^2) :
    ∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.totalDegree ≤ 3*d ∧
      ∀ i ∈ S, resX (r i) (s i) (h i) F = 0 := by
  let L : restrictDegree (Fin 3) K d →ₗ[K] (S × Fin (3*d+1) → K) :=
    { toFun := fun F v =>
        (resX (r v.1) (s v.1) (h v.1) F.val).coeff v.2
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hdim : Module.finrank K (S × Fin (3*d+1) → K) <
      Module.finrank K (restrictDegree (Fin 3) K d) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, boxRank]
    calc
      _ ≤ 4*S.card * (d+1) := by nlinarith
      _ ≤ d^2 * (d+1) := Nat.mul_le_mul_right _ hsize
      _ < (d+1)^3 := by nlinarith
  obtain ⟨F,hF,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) hdim)
  have hd := boxDegree d F.property
  refine ⟨F.val, mt Submodule.coe_eq_zero.mp hne, hd, ?_⟩
  intro i hi
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < 3*d+1
  · exact congrFun (LinearMap.mem_ker.mp hF) (⟨i,hi⟩,⟨n,hn⟩)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (((degreeX _ _ _ _).trans hd).trans_lt (Nat.lt_of_not_ge (mt Nat.lt_succ_of_le hn)))

/-- Vanishing identically on many distinct projected rows forces dependence
on the third variable. Below the characteristic its derivative cannot vanish. -/
private theorem pd_ne_zero [Infinite K] {p : ℕ} [CharP K p]
    (S : Finset ι) (r s h : ι → K) (hr : Set.InjOn r ↑S)
    (F : MvPolynomial (Fin 3) K) (hF : F ≠ 0) (hd : F.totalDegree < S.card)
    (hp : F.totalDegree < p) (hvan : ∀ i ∈ S, resX (r i) (s i) (h i) F = 0) :
    pderiv (2 : Fin 3) F ≠ 0 := by
  intro hpd
  have hvar := not_mem_vars_of_pd_eq_zero _ _ hp hpd
  apply hF
  apply MvPolynomial.funext
  intro f
  have hy : resY (f 0) 0 (f 2) F = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f:=fun i : S => r i) (Set.injOn_iff_injective.mp hr) ?_ ?_
    · intro i
      rw [evalY]
      have he := evalX (r i) (s i) (h i) (f 0) F
      rw [hvan i i.property,Polynomial.eval_zero] at he
      refine Eq.trans ?_ he.symm
      unfold MvPolynomial.eval
      refine eval₂Hom_congr' rfl ?_ rfl
      intro j hj _
      fin_cases j
      · rfl
      · rfl
      · exact (hvar hj).elim
    · rw [Fintype.card_coe]
      exact (degreeY _ _ _ _).trans_lt hd
  have he := evalY (f 0) 0 (f 2) (f 1) F
  have hf : ![f 0,f 1,f 2] = f := by
    ext i
    fin_cases i <;> rfl
  rw [hy,Polynomial.eval_zero,zero_mul,zero_add,hf] at he
  rw [map_zero]
  exact he.symm

/-- A polynomial vanishing on each X-line whose last partial is nonzero on
some X-line. This avoids any need to switch the two families of lines. -/
theorem interpolate [Infinite K] {p d : ℕ} [CharP K p] (S : Finset ι)
    (r s h : ι → K) (hr : Set.InjOn r ↑S)
    (hbig : 3*d < S.card) (hsize : 4*S.card ≤ d^2) (hchar : 3*d < p) :
    ∃ F : MvPolynomial (Fin 3) K, F.totalDegree ≤ 3*d ∧
      (∀ i ∈ S, resX (r i) (s i) (h i) F = 0) ∧
      ∃ i ∈ S, resX (r i) (s i) (h i) (pderiv (2:Fin 3) F) ≠ 0 := by
  classical
  let P (n : ℕ) := ∃ F : MvPolynomial (Fin 3) K, F ≠ 0 ∧ F.totalDegree ≤ n ∧
    ∀ i ∈ S, resX (r i) (s i) (h i) F = 0
  have hP : P (3*d) := exists_interp S r s h hsize
  have hex : ∃ n, P n := ⟨_,hP⟩
  obtain ⟨F,hF,hdeg,hvan⟩ := Nat.find_spec hex
  have hd := hdeg.trans (Nat.find_min' hex hP)
  refine ⟨F,hd,hvan,?_⟩
  have hpd := pd_ne_zero S r s h hr F hF (hd.trans_lt hbig) (hd.trans_lt hchar) hvan
  by_contra! hbad
  have hlt := (degpd_lt _ _ hpd).trans_le hdeg
  exact hlt.not_ge (Nat.find_min' hex ⟨_,hpd,le_rfl,hbad⟩)

#print axioms interpolate
end SmoothEnergy.Inc

/-! Affine rigidity of a rational function with zero second derivative
in degree below the characteristic. -/

set_option autoImplicit false
namespace SmoothEnergy.Inc
open Polynomial

variable {K : Type} [Field K] {p : ℕ} [CharP K p]

private theorem factorial_regular {n : ℕ} (h : n < p) :
    (n.factorial : K) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (fun e => (not_le.mpr h) (Nat.le_of_dvd (Nat.succ_pos n)
      ((CharP.cast_eq_zero_iff K p _).mp e))) (ih (Nat.lt_of_succ_lt h))

/-- Below the characteristic, a polynomial is determined by its ordinary
derivatives at a single point. -/
private theorem all_derivatives_zero (F : K[X]) (hF : F.natDegree < p)
    (c : K) (hv : ∀ n : ℕ, (derivative^[n] F).eval c = 0) : F = 0 := by
  have hd : (derivative^[F.natDegree] F).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative F _).trans (Nat.sub_self _).le)
  have h := hv F.natDegree
  rw [eq_C_of_natDegree_eq_zero hd, eval_C, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul] at h
  exact leadingCoeff_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (factorial_regular hF))

/-- Every derivative of a solution of a second-order homogeneous equation is
a linear combination of the solution and its first derivative after clearing
denominators regular at c. -/
private theorem jet_relation (F U V W : K[X]) (c : K) (hu : U.eval c ≠ 0)
    (he : U * derivative (derivative F) = V * F + W * derivative F) (n : ℕ) :
    ∃ L M N : K[X], L.eval c ≠ 0 ∧
      L * (derivative^[n] F) = M * F + N * derivative F := by
  induction n with
  | zero => exact ⟨1,1,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨L,M,N,hL,h⟩ := ih
    have dh := congrArg derivative h
    simp only [map_add,derivative_mul] at dh
    refine ⟨U * L^2, U * (L * derivative M - derivative L * M) + L * N * V,
      U * (L * (M + derivative N) - derivative L * N) + L * N * W, ?_, ?_⟩
    · rw [eval_mul,eval_pow]
      exact mul_ne_zero hu (pow_ne_zero _ hL)
    · rw [Function.iterate_succ_apply']
      linear_combination U * L * dh - U * derivative L * h + L * N * he

private theorem second_order_unique (F U V W : K[X]) (hF : F.natDegree < p)
    (c : K) (hu : U.eval c ≠ 0) (h₀ : F.eval c = 0) (h₁ : (derivative F).eval c = 0)
    (he : U * derivative (derivative F) = V * F + W * derivative F) : F = 0 := by
  apply all_derivatives_zero F hF c
  intro n
  obtain ⟨L,M,N,hL,h⟩ := jet_relation F U V W c hu he n
  have hh := congrArg (eval c) h
  simp only [eval_add,eval_mul,h₀,h₁,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hL

/-- The differential identity for a pair A,B forces A/B to agree with
its affine tangent at c wherever the quotient is defined. -/
theorem tangent (A B : K[X]) (ha : A.natDegree + 1 < p) (hb : B.natDegree + 1 < p)
    (c : K) (hc : B.eval c ≠ 0)
    (he : B^2 * derivative (derivative A) - B * derivative (derivative B) * A -
      2 * B * derivative B * derivative A + 2 * (derivative B)^2 * A = 0) :
    ∃ a b : K, ∀ x : K, A.eval x = (a*x+b) * B.eval x := by
  let v := A.eval c / B.eval c
  let a := ((derivative A).eval c - v * (derivative B).eval c) / B.eval c
  let b := v - a*c
  let L : K[X] := C a * X + C b
  have hv : v * B.eval c = A.eval c := div_mul_cancel₀ _ hc
  have hs : a * B.eval c = (derivative A).eval c - v * (derivative B).eval c :=
    div_mul_cancel₀ _ hc
  have hl : L.eval c = v := by simp [L,b]
  have hl' : derivative L = C a := by simp [L,derivative_mul]
  have hl₁ : L.natDegree ≤ 1 := by
    refine natDegree_add_le _ _ |>.trans (max_le ?_ ?_)
    · exact (natDegree_mul_le.trans (by simp))
    · simp
  have hr : (A - L * B).natDegree < p := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact Nat.lt_of_succ_lt ha
    · refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [add_comm]
      exact lt_of_le_of_lt (Nat.add_le_add_left hl₁ _) hb
  have hr₀ : (A - L * B).eval c = 0 := by
    rw [eval_sub,eval_mul,hl,hv,sub_self]
  have hr₁ : (derivative (A - L * B)).eval c = 0 := by
    rw [map_sub,derivative_mul,eval_sub,eval_add,eval_mul,eval_mul,hl,hl',eval_C,hs]
    ring
  have hzero : A - L * B = 0 := by
    apply second_order_unique _ (B^2) (B * derivative (derivative B) - 2 * (derivative B)^2)
      (2 * B * derivative B) hr c (by rw [eval_pow]; exact pow_ne_zero _ hc) hr₀ hr₁
    simp only [map_sub,map_add,derivative_mul,hl',derivative_C]
    linear_combination he
  refine ⟨a,b,fun x => ?_⟩
  rw [sub_eq_zero.mp hzero]
  simp [L]

#print axioms tangent
end SmoothEnergy.Inc

/-! Exclusion of dense collision graphs by interpolation on one family. -/
set_option autoImplicit false
namespace SmoothEnergy.Inc
open Finset Polynomial
variable {K ι : Type} [Field K]

private theorem vanish_of_many (P : Polynomial K) (Z : Finset ι) (w : ι → K)
    (hw : Set.InjOn w ↑Z) (hd : P.natDegree < Z.card)
    (hz : ∀ k ∈ Z, P.eval (w k) = 0) : P = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hw.injective
  · exact fun i => hz i.val i.property
  simpa using hd

private theorem across [DecidableEq K] (F : MvPolynomial (Fin 3) K)
    (S : Finset ι) (r s h : ι → K) (hr : Set.InjOn r ↑S)
    (hz : ∀ i ∈ S, resX (r i) (s i) (h i) F = 0) (w b j : K)
    (hd : (resY w b j F).natDegree < (S.filter fun i => s i*w+h i=b*r i+j).card) :
    resY w b j F = 0 := by
  refine vanish_of_many _ _ _ (hr.mono (filter_subset _ S)) hd ?_
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [evalY, ← he, ← evalX, hz i hi, eval_zero]

/-- The slope and intercept of all regular neighbours of one line must both
be affine functions of the same parameter. -/
private theorem line_bound [DecidableEq K] {p d m : ℕ} [CharP K p]
    (r s h : K) (T : Finset ι) (w b j : ι → K) (hw : Set.InjOn w ↑T)
    (hgrid : ∀ (Z : Finset ι), Z ⊆ T → ∀ a c f g : K, (∀ k ∈ Z, b k = a*w k+c) →
      (∀ k ∈ Z, j k = f*w k+g) → Z.card ≤ m)
    (hchar : 3*d+1 < p)
    (F : MvPolynomial (Fin 3) K) (hd : F.totalDegree ≤ 3*d) (hf : resX r s h F = 0)
    (hn : resX r s h (MvPolynomial.pderiv 2 F) ≠ 0)
    (hg : ∀ k ∈ T, resY (w k) (b k) (j k) F = 0)
    (hh : ∀ k ∈ T, resY (w k) (b k) (j k) (curv s F) = 0)
    (he : ∀ k ∈ T, s*w k+h=b k*r+j k)
    (hm : 12*d+m < T.card) : False := by
  let A := resX r s h (MvPolynomial.pderiv 1 F)
  let B := resX r s h (MvPolynomial.pderiv 2 F)
  have ha : A.natDegree ≤ 3*d := (degreeX r s h _).trans ((degpd _ _).trans hd)
  have hb : B.natDegree ≤ 3*d := (degreeX r s h _).trans ((degpd _ _).trans hd)
  have hc (k) (hk : k ∈ T) :=
    cross_point r s h (w k) (b k) (j k) F hf (hg k hk) (hh k hk) (he k hk)
  have hode : B^2 * derivative (derivative A) - B * derivative (derivative B) * A -
      2 * B * derivative B * derivative A + 2 * (derivative B)^2 * A = 0 :=
    vanish_of_many _ _ _ hw ((ode_degree A B ha hb).trans_lt (by omega)) (fun k hk => (hc k hk).2)
  let Z := T.filter fun k => B.eval (w k) ≠ 0
  have hz : m < Z.card := by
    have hp : (T.filter fun k => B.eval (w k) = 0).card ≤ B.natDegree := by
      by_contra! hbad
      exact hn (vanish_of_many B _ _ (hw.mono (filter_subset _ _)) hbad
        (fun _ hk => (mem_filter.mp hk).2))
    have hcount := card_filter_add_card_filter_not (s:=T) (fun k => B.eval (w k) = 0)
    have hcount' : (T.filter fun k => B.eval (w k) = 0).card + Z.card = T.card := hcount
    omega
  obtain ⟨k,hk⟩ := card_pos.mp (Nat.zero_le m |>.trans_lt hz)
  obtain ⟨a,c,hl⟩ := tangent (p:=p) A B (by omega) (by omega)
    (w k) (mem_filter.mp hk).2 hode
  have hβ (k) (hk : k ∈ Z) : b k = (-a)*w k + (-c) := by
    obtain ⟨ht,hb'⟩ := mem_filter.mp hk
    have heq : A.eval (w k) + b k * B.eval (w k) = 0 := (hc k ht).1
    rw [hl] at heq
    apply mul_right_cancel₀ hb'
    linear_combination heq
  refine hz.not_ge (hgrid Z (filter_subset _ _) (-a) (-c) (s+a*r) (h+c*r) hβ ?_)
  intro i hi
  have hi' := he i (mem_filter.mp hi).1
  rw [hβ i hi] at hi'
  linear_combination -hi'

/-- On a minimal polynomial for the first family, the second family
propagates the curvature equation back to a line where F_Z is nonzero. -/
theorem noDense : NoDense := by
  intro K ι _ _ _ p d m _ S T r s h w b j hT hsize hchar hr hw hg hleft hright
  have hbig : 3*d < S.card := by
    obtain ⟨k,hk⟩ := hT
    have ht := (hright k hk).trans_le (card_filter_le _ _)
    omega
  obtain ⟨F,hd,hf,i,hi,hn⟩ := interpolate (p:=p) S r s h hr hbig hsize (by omega)
  have hF (k) (hk : k ∈ T) : resY (w k) (b k) (j k) F = 0 := by
    refine across F S r s h hr hf _ _ _ ((degreeY _ _ _ _).trans_lt ?_)
    exact (show F.totalDegree ≤ 12*d+m by omega).trans_lt (hright k hk)
  have hH (k) (hk : k ∈ T) : resY (w k) (b k) (j k) (curv (s i) F) = 0 := by
    refine across _ S r s h hr (fun t ht => curv_vanish _ _ _ _ F (hf t ht)) _ _ _
      ((curv_degree _ _ _ _ _).trans_lt ?_)
    exact (show 3*F.totalDegree ≤ 12*d+m by omega).trans_lt (hright k hk)
  let Z := T.filter fun k => s i*w k+h i=b k*r i+j k
  have hZ : Z ⊆ T := filter_subset _ _
  exact line_bound (m:=m) (p:=p) (d:=d) (r i) (s i) (h i) Z w b j (hw.mono hZ)
    (fun Z' hz => hg Z' (hz.trans hZ)) hchar F hd (hf i hi) hn
    (fun k hk => hF k (hZ hk)) (fun k hk => hH k (hZ hk))
    (fun k hk => (mem_filter.mp hk).2) (hleft i hi)

#print axioms noDense

end SmoothEnergy.Inc

/-! The collision graph on an unequal Cartesian box. Its interpolation
degree depends on the volume. Only the line obstruction uses a side length. -/
set_option autoImplicit false
namespace SmoothEnergy.Inc
open Finset

variable {p : ℕ} [Fact p.Prime]

theorem mix_collision {m d : ℕ} (U V B C : Finset (ZMod p))
    (hu : U.card ≤ m) (hv : V.card ≤ m) (hb : B.card ≤ m)
    (hsize : 4 * (U.card * V.card * B.card) ≤ d^2) (hchar : 3*d+1 < p) :
    (Prime.incidences U V B C)^2 ≤
      C.card * (2 * (U.card * V.card * B.card) * (12*d + m)) := by
  classical
  have : Infinite (RatFunc (ZMod p)) :=
    Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  obtain ⟨r,s,t,w,b,j,hr,hw,hcross,hgrid⟩ := coords U V B hu hv hb
  let S := U ×ˢ V ×ˢ B
  have hS : S.card = U.card * V.card * B.card := by
    rw [show S = U ×ˢ V ×ˢ B from rfl, card_product, card_product, mul_assoc]
  rw [← hS] at hsize ⊢
  refine (collision_bound U V B C).trans (Nat.mul_le_mul_left _ ?_)
  let E (i k : ZMod p × ZMod p × ZMod p) := s i*w k+t i=b k*r i+j k
  calc
    _ = ∑ i ∈ S, (S.filter (E i)).card := by
      refine sum_congr rfl fun i _ => congrArg Finset.card (filter_congr fun k _ =>
        (hcross i k).symm)
    _ ≤ _ := by
      rw [two_mul]
      by_contra! hbad
      obtain ⟨A,D,hA,hD,_,hDne,h1,h2⟩ := dense S S E _ hbad
      exact noDense (p:=p) (d:=d) (m:=m) A D r s t w b j hDne
        ((Nat.mul_le_mul_left 4 (card_le_card hA)).trans hsize) hchar
        (hr.mono hA) (hw.mono hD) (fun Z hz => hgrid Z (hz.trans hD)) h1 h2

theorem mix_volume (U V B C : Finset (ZMod p)) :
    Prime.incidences U V B C ≤ U.card * V.card * B.card := by
  rw [Prime.incidences_eq]
  calc
    _ ≤ ∑ _ ∈ B, ∑ _ ∈ U, V.card :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_filter_le _ _
    _ = _ := by simp only [sum_const, smul_eq_mul]; ring

private theorem mix_nonzero (U V B C : Finset (ZMod p)) (hu : (0:ZMod p) ∉ U) :
    Prime.incidences U V B C ≤ C.card * (U.card * B.card) := by
  calc
    _ ≤ ∑ _ ∈ C, ∑ _ ∈ U, B.card := by
      refine sum_le_sum fun w _ => sum_le_sum fun u hu' => ?_
      refine card_le_card_of_injOn (fun v => w - u*v) (fun _ hv => (mem_filter.mp hv).2) ?_
      intro v _ v' _ he
      have h : u ≠ 0 := fun h => hu (h ▸ hu')
      exact mul_left_cancel₀ h (sub_right_inj.mp he)
    _ = _ := by simp [smul_eq_mul]

/-- Each of the three input coordinates is determined by the other two and
the output as long as both multiplicative coordinates are nonzero. -/
theorem mix_side (U V B C : Finset (ZMod p))
    (hu : (0:ZMod p) ∉ U) (hv : (0:ZMod p) ∉ V) :
    max (max U.card V.card) B.card * Prime.incidences U V B C ≤
      U.card * V.card * B.card * C.card := by
  have hswap : Prime.incidences U V B C = Prime.incidences V U B C := by
    unfold Prime.incidences
    refine sum_congr rfl fun w _ => ?_
    simp only [card_filter]
    rw [sum_comm]
    simp_rw [mul_comm]
  rcases max_choice (max U.card V.card) B.card with h|h
  · rw [h]
    rcases max_choice U.card V.card with h'|h'
    · rw [h', hswap]
      exact (Nat.mul_le_mul_left _ (mix_nonzero V U B C hv)).trans_eq (by ring)
    · rw [h']
      exact (Nat.mul_le_mul_left _ (mix_nonzero U V B C hu)).trans_eq (by ring)
  · have hi : Prime.incidences U V B C ≤ C.card * (U.card * V.card) := by
      calc
        _ ≤ ∑ _ ∈ C, ∑ _ ∈ U, V.card :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_filter_le _ _
        _ = _ := by simp [smul_eq_mul]
    rw [h]
    exact (Nat.mul_le_mul_left _ hi).trans_eq (by ring)

end SmoothEnergy.Inc

/-! The centered incidence vectors of distinct affine points have
nonpositive inner product. Keep the two box volumes separate. -/
set_option autoImplicit false
namespace SmoothEnergy.Inc
open Finset

variable {p : ℕ} [Fact p.Prime]

private noncomputable def onGraph (l x : ZMod p × ZMod p) : ℝ :=
  if l.1*x.1 + l.2 = x.2 then 1 else 0

private theorem graph_sum (x : ZMod p × ZMod p) :
    ∑ l, onGraph l x = (p : ℝ) := by
  rw [← univ_product_univ, sum_product]
  simp [onGraph, ← eq_sub_iff_add_eq', ZMod.card]

private theorem graph_pair (x y : ZMod p × ZMod p) :
    (∑ l, onGraph l x * onGraph l y) ≤ 1 + if x = y then (p : ℝ) else 0 := by
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    rw [← graph_sum x]
    exact sum_le_sum (fun l _ => by unfold onGraph; split <;> simp)
  rw [ite_eq_right he, add_zero]
  let S := (univ : Finset (ZMod p × ZMod p)).filter fun l =>
    l.1*x.1+l.2 = x.2 ∧ l.1*y.1+l.2 = y.2
  have hs : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro l hl l' hl'
    simp only [S, mem_filter, mem_univ, true_and] at hl hl'
    have hx : x.1 ≠ y.1 := by
      intro h
      exact he (Prod.ext h (hl.1.symm.trans (by rw [h,hl.2])))
    have h₁ : l.1 = l'.1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
      linear_combination hl.1 - hl.2 - hl'.1 + hl'.2
    apply Prod.ext h₁
    exact add_left_cancel (show l.1*x.1+l.2 = l.1*x.1+l'.2 by rw [hl.1, h₁, hl'.1])
  rw [← Nat.cast_one (R:=ℝ)]
  refine le_trans ?_ (Nat.cast_le.mpr hs)
  simp only [S, ← sum_boole]
  refine sum_le_sum fun l _ => ?_
  unfold onGraph
  split <;> split <;> simp_all

private theorem centered_pair (x y : ZMod p × ZMod p) :
    (∑ l, (onGraph l x - 1 / (p:ℝ)) * (onGraph l y - 1 / (p:ℝ))) ≤
      if x = y then (p:ℝ) else 0 := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, graph_sum, Nat.cast_mul]
  have h := graph_pair x y
  have h₁ : (p:ℝ) * (1 / (p:ℝ)) = 1 := by field_simp
  have h₂ : (1 / (p:ℝ)) * (p:ℝ) = 1 := by field_simp
  have h₃ : ((p:ℝ) * p) * ((1 / (p:ℝ)) * (1 / p)) = 1 := by field_simp
  linarith only [h, h₁, h₂, h₃]

theorem mix_variance (U V B C : Finset (ZMod p)) :
    (Prime.incidences U V B C : ℝ) ≤
      (U.card:ℝ) * V.card * B.card * C.card / p +
      Real.sqrt ((p:ℝ) * (U.card * V.card * B.card) * C.card) := by
  let L := U ×ˢ B
  let P := V ×ˢ C
  let D := fun l => ∑ x ∈ P, (onGraph l x - 1 / (p:ℝ))
  have hs : ∑ l, (D l)^2 ≤ P.card * (p:ℝ) := by
    calc
      _ = ∑ x ∈ P, ∑ y ∈ P, ∑ l,
          (onGraph l x - 1 / (p:ℝ)) * (onGraph l y - 1 / (p:ℝ)) := by
        simp only [D, sq, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl (fun x _ => ?_)
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _)
      _ ≤ ∑ x ∈ P, ∑ y ∈ P, (if x = y then (p:ℝ) else 0) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => centered_pair x y
      _ = _ := by simp
  have hi : (Prime.incidences U V B C : ℝ) = ∑ l ∈ L, ∑ x ∈ P, onGraph l x := by
    rw [Prime.incidences_eq, sum_comm]
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      L, P, onGraph, sum_product, sum_ite_eq]
  rw [add_comm, ← sub_le_iff_le_add, hi]
  have he : (∑ l ∈ L, ∑ x ∈ P, onGraph l x) - U.card * (V.card:ℝ) * B.card * C.card / p =
      ∑ l ∈ L, D l := by
    simp only [D, sum_sub_distrib, sum_const, nsmul_eq_mul, L, P, card_product, Nat.cast_mul]
    ring
  rw [he]
  refine Real.le_sqrt_of_sq_le ?_
  calc
    _ ≤ (L.card : ℝ) * ∑ l ∈ L, (D l)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq L (fun _ => (1 : ℝ)) D
    _ ≤ (L.card : ℝ) * (P.card * (p:ℝ)) := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun _ _ _ => sq_nonneg _)).trans hs)
      (by positivity)
    _ = _ := by simp only [L, P, card_product, Nat.cast_mul]; ring

end SmoothEnergy.Inc

/-! Unequal Cartesian incidences. For volume t of the first three sets,
the squared error is bounded by a constant times t √t times the output size. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset

private theorem mix_error_sq {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) :
    (x^(3/4:ℝ) * w^(1/2:ℝ))^2 = x * Real.sqrt x * w := by
  rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hw, ← Real.rpow_mul_natCast hx,
    show (3/4:ℝ) * (↑(2:ℕ) : ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

private theorem mix_degree {t : ℕ} (ht : 0 < t) :
    ((2*(Nat.sqrt t + 1) : ℕ) : ℝ) ≤ 4 * Real.sqrt t := by
  have hs : (Nat.sqrt t : ℝ) ≤ Real.sqrt t :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' t)
  have h₁ : 1 ≤ Real.sqrt t :=
    Real.le_sqrt_of_sq_le (by simpa using (Nat.one_le_cast.mpr ht : (1:ℝ) ≤ t))
  push_cast
  linarith only [hs,h₁]

private theorem mix_estimate {I t m w p : ℕ} (hvol : I ≤ t) (hside : m * I ≤ t * w)
    (hvar : (I:ℝ) ≤ (t:ℝ) * w / p + Real.sqrt ((p:ℝ) * t * w))
    (hcol : ∀ d : ℕ, 4*t ≤ d^2 → 3*d+1 < p → I^2 ≤ w * (2*t*(12*d+m))) :
    (I:ℝ) ≤ 100 * (((t:ℝ)^(3/4:ℝ)) * (w:ℝ)^(1/2:ℝ) + (t:ℝ)*w/p) := by
  rcases eq_zero_or_pos t with ht|ht
  · rw [Nat.eq_zero_of_le_zero (hvol.trans_eq ht), Nat.cast_zero]
    positivity
  have h₁ : 1 ≤ Real.sqrt t :=
    Real.le_sqrt_of_sq_le (by simpa using (Nat.one_le_cast.mpr ht : (1:ℝ) ≤ t))
  have he := mix_error_sq (Nat.cast_nonneg t) (Nat.cast_nonneg w)
  rw [mul_add]
  rcases le_or_gt (m:ℝ) (Real.sqrt t) with hm|hm
  · let d := 2*(Nat.sqrt t+1)
    have hd : (d:ℝ) ≤ 4 * Real.sqrt t := mix_degree ht
    rcases lt_or_ge (3*d+1) p with hp|hp
    · have hsize : 4*t ≤ d^2 := by
        calc
          _ ≤ 4*(Nat.sqrt t+1)^2 := Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' _).le
          _ = d^2 := by unfold d; ring
      have hi : (I:ℝ)^2 ≤ (w:ℝ) * (2*t*(12*(d:ℝ)+m)) := by
        exact_mod_cast hcol d hsize hp
      refine le_add_of_le_of_nonneg (le_of_sq_le_sq (hi.trans ?_) (by positivity)) (by positivity)
      rw [mul_pow, he]
      calc
        _ = (2 * (12*(d:ℝ)+m)) * ((t:ℝ) * w) := by ring
        _ ≤ 100^2 * Real.sqrt t * ((t:ℝ) * w) :=
          mul_le_mul_of_nonneg_right (by linarith only [hd,hm,h₁]) (by positivity)
        _ = _ := by ring
    · have hp' : (p:ℝ) ≤ 3*(d:ℝ)+1 := by exact_mod_cast hp
      refine hvar.trans ?_
      rw [add_comm]
      refine add_le_add (le_of_sq_le_sq ?_ (by positivity)) (le_mul_of_one_le_left
        (by positivity) (by norm_num))
      rw [Real.sq_sqrt (by positivity), mul_pow, he]
      calc
        _ ≤ 100^2 * Real.sqrt t * (t:ℝ) * w := by
          gcongr
          linarith only [hp',hd,h₁]
        _ = _ := by ring
  · have hs : (m:ℝ) * I ≤ (t:ℝ) * w := by exact_mod_cast hside
    have hi : (I:ℝ) ≤ Real.sqrt t * w := by
      apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h₁)
      rw [← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_right hm.le (by positivity)).trans hs
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num))
    apply le_of_sq_le_sq _ (by positivity)
    rw [he, mul_assoc, sq]
    exact mul_le_mul (Nat.cast_le.mpr hvol) hi (by positivity) (by positivity)

/-- An asymmetric estimate for uv+b=c in any four sets, with u and v nonzero. -/
theorem prime_mix {p : ℕ} [Fact p.Prime] (U V B C : Finset (ZMod p))
    (hu : (0:ZMod p) ∉ U) (hv : (0:ZMod p) ∉ V) :
    (Prime.incidences U V B C : ℝ) ≤ 100 *
      ((((U.card:ℝ) * V.card * B.card)^(3/4:ℝ)) * (C.card:ℝ)^(1/2:ℝ) +
       (U.card:ℝ)*V.card*B.card*C.card/(p:ℝ)) := by
  have h := mix_estimate (p:=p) (Inc.mix_volume U V B C) (Inc.mix_side U V B C hu hv)
    (by simpa only [Nat.cast_mul] using Inc.mix_variance U V B C)
    (fun _ => Inc.mix_collision U V B C (by omega) (by omega) (by omega))
  simpa only [Nat.cast_mul] using h

#print axioms prime_mix
end SmoothEnergy.Tree

/-! A dyadic level bound for positive linear functionals. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset
noncomputable section

def mixFactor (p : ℕ) : ℝ := 2 * ((Nat.log 2 p : ℝ) + 2)
def mixLoss (p : ℕ) : ℝ := 100 * (mixFactor p)^4

/-- One superlevel set (or the tail) captures the functional up to a logarithm.
The same chosen set controls all moments, including the first. -/
theorem mix_level {p : ℕ} {A : Finset ℕ} {a F : ℕ → ℝ}
    (ha : A.card ≤ p) (ha₀ : ∀ i ∈ A, 0 ≤ a i) (hF : ∀ i ∈ A, 0 ≤ F i) :
    ∃ I ⊆ A, ∃ z : ℝ, 0 ≤ z ∧
      (∀ r : ℝ, 1 ≤ r → z^r * (I.card : ℝ) ≤ ∑ i ∈ A, (a i)^r) ∧
      ∑ i ∈ A, a i * F i ≤ mixFactor p * z * ∑ i ∈ I, F i := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, Subset.rfl, 0, le_rfl, ?_, ?_⟩ <;> simp
  obtain ⟨x,hx,hm⟩ := exists_max_image A a hne
  have hx₀ := ha₀ x hx
  let L := Nat.log 2 p + 1
  let w (j : ℕ) := a x / 2^j
  let S (j : ℕ) := A.filter fun i => w j ≤ a i ∨ j = L
  have hw (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  have hs (j : ℕ) : S j ⊆ A := filter_subset _ _
  have hc (i : ℕ) (hi : i ∈ A) : ∃ j ∈ range (L+1), i ∈ S j ∧ a i ≤ 2*w j := by
    have he : ∃ j, i ∈ S j := ⟨L, mem_filter.mpr ⟨hi,Or.inr rfl⟩⟩
    have hl : Nat.find he ≤ L := Nat.find_min' he (mem_filter.mpr ⟨hi,Or.inr rfl⟩)
    refine ⟨Nat.find he, mem_range.mpr (Nat.lt_succ_of_le hl), Nat.find_spec he, ?_⟩
    cases hj : Nat.find he with
    | zero =>
      simp only [w, pow_zero, div_one]
      linarith only [hm i hi,hx₀]
    | succ j =>
      have ht : a i < w j := lt_of_not_ge fun h =>
        Nat.find_min he (by rw [hj]; exact Nat.lt_succ_self j) (mem_filter.mpr ⟨hi,Or.inl h⟩)
      apply ht.le.trans_eq
      unfold w
      rw [pow_succ]
      field_simp
  let g (j i : ℕ) := if i ∈ S j then w j * F i else 0
  have hg (i : ℕ) (hi : i ∈ A) (j : ℕ) : 0 ≤ g j i := by
    unfold g
    split
    · exact mul_nonneg (hw _) (hF i hi)
    exact le_rfl
  obtain ⟨j,_,hj⟩ := exists_max_image (range (L+1))
    (fun j => ∑ i ∈ A, g j i) (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  refine ⟨S j, hs j, w j, hw j, ?_, ?_⟩
  · intro r hr
    have hr₀ := zero_le_one.trans hr
    have hpow (i : ℕ) (hi : i ∈ A) := Real.rpow_nonneg (ha₀ i hi) r
    by_cases hjL : j = L
    · have hd : (A.card : ℝ) ≤ (2:ℝ)^j := by
        rw [hjL]
        exact_mod_cast ha.trans (Nat.lt_pow_succ_log_self one_lt_two p).le
      have hd' : ((S j).card : ℝ) ≤ ((2:ℝ)^j)^r :=
        (Nat.cast_le.mpr (card_le_card (hs j))).trans (hd.trans
          (Real.self_le_rpow_of_one_le (one_le_pow₀ (by norm_num)) hr))
      refine (mul_le_mul_of_nonneg_left hd' (Real.rpow_nonneg (hw j) r)).trans ?_
      rw [← Real.mul_rpow (hw j) (by positivity)]
      unfold w
      rw [div_mul_cancel₀ _ (by positivity)]
      exact single_le_sum hpow hx
    have ht : ∀ i ∈ S j, w j ^ r ≤ a i ^ r := fun i hi =>
      Real.rpow_le_rpow (hw j) ((mem_filter.mp hi).2.resolve_right hjL) hr₀
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg (hs j) (fun i hi _ => hpow i hi))
  calc
    _ ≤ ∑ i ∈ A, 2 * ∑ t ∈ range (L+1), g t i := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨t,ht,hit,hb⟩ := hc i hi
      refine (mul_le_mul_of_nonneg_right hb (hF i hi)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      simpa only [g,ite_eq_left hit] using
        (single_le_sum (f := fun t => g t i) (fun t _ => hg i hi t) ht)
    _ ≤ 2 * ((range (L+1)).card • ∑ i ∈ A, g j i) := by
      rw [← mul_sum,sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ hj) zero_le_two
    _ = _ := by
      have hgj : ∑ i ∈ A, g j i = w j * ∑ i ∈ S j, F i := by
        simp only [g, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs j), mul_sum]
      rw [card_range, nsmul_eq_mul, hgj]
      unfold mixFactor L
      push_cast
      ring
end
end SmoothEnergy.Tree

/-! Weighted incidence bound from the rectangular subbox bound. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree
open Finset
noncomputable section

private theorem level_norm {I A : Finset ℕ} {z : ℝ} {a : ℕ → ℝ} {r s : ℝ}
    (hz : 0 ≤ z) (hr : 1 ≤ r) (hs : 0 ≤ s) (hrs : r*s = 1)
    (h : ∀ t : ℝ, 1 ≤ t → z^t * (I.card : ℝ) ≤ ∑ i ∈ A, (a i)^t) :
    z * (I.card : ℝ)^s ≤ (∑ i ∈ A, (a i)^r)^s := by
  have hh := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hz _) (Nat.cast_nonneg _)) (h r hr) hs
  rwa [Real.mul_rpow (Real.rpow_nonneg hz _) (Nat.cast_nonneg _),
    ← Real.rpow_mul hz, hrs, Real.rpow_one] at hh

private theorem level_one {I A : Finset ℕ} {z : ℝ} {a : ℕ → ℝ}
    (h : ∀ t : ℝ, 1 ≤ t → z^t * (I.card : ℝ) ≤ ∑ i ∈ A, (a i)^t) :
    z * (I.card : ℝ) ≤ ∑ i ∈ A, a i := by
  simpa only [Real.rpow_one] using h 1 le_rfl

/-- Dyadic reduction costs one logarithm per variable. -/
theorem weighted_line {p : ℕ} (hp : 1 ≤ p) (A B C D : Finset ℕ)
    (ha : A.card ≤ p) (hb : B.card ≤ p) (hc : C.card ≤ p) (hd : D.card ≤ p)
    (a b c d : ℕ → ℝ)
    (ha₀ : ∀ i ∈ A, 0 ≤ a i) (hb₀ : ∀ i ∈ B, 0 ≤ b i)
    (hc₀ : ∀ i ∈ C, 0 ≤ c i) (hd₀ : ∀ i ∈ D, 0 ≤ d i)
    (hu : ∀ I ⊆ A, ∀ J ⊆ B, ∀ K ⊆ C, ∀ T ⊆ D,
      ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, ∑ l ∈ T, line p i j k l ≤
        100 * ((((I.card:ℝ) * J.card * K.card)^(3/4:ℝ)) * (T.card:ℝ)^(1/2:ℝ) +
        (I.card:ℝ)*J.card*K.card*T.card/(p:ℝ))) :
    ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, ∑ l ∈ D, a i*b j*c k*d l*line p i j k l ≤
    mixLoss p *
      ((∑ i ∈ A, (a i)^(4/3:ℝ))^(3/4:ℝ) * (∑ i ∈ B, (b i)^(4/3:ℝ))^(3/4:ℝ) *
        (∑ i ∈ C, (c i)^(4/3:ℝ))^(3/4:ℝ) * (∑ i ∈ D, (d i)^2)^(1/2:ℝ) +
        (∑ i ∈ A, a i)*(∑ i ∈ B, b i)*(∑ i ∈ C, c i)*(∑ i ∈ D, d i)/(p:ℝ)) := by
  have hline (i j k l : ℕ) : 0 ≤ line p i j k l := by unfold line; split <;> norm_num
  obtain ⟨I,hI,x,hx,hx',h₁⟩ := mix_level ha ha₀
    (F := fun i => ∑ j ∈ B, ∑ k ∈ C, ∑ l ∈ D, b j*(c k*(d l*line p i j k l)))
    (fun i _ => sum_nonneg fun j hj => sum_nonneg fun k hk => sum_nonneg fun l hl =>
      mul_nonneg (hb₀ j hj) (mul_nonneg (hc₀ k hk) (mul_nonneg (hd₀ l hl) (hline i j k l))))
  obtain ⟨J,hJ,y,hy,hy',h₂⟩ := mix_level hb hb₀
    (F := fun j => ∑ i ∈ I, ∑ k ∈ C, ∑ l ∈ D, c k*(d l*line p i j k l))
    (fun j _ => sum_nonneg fun i _ => sum_nonneg fun k hk => sum_nonneg fun l hl =>
      mul_nonneg (hc₀ k hk) (mul_nonneg (hd₀ l hl) (hline i j k l)))
  obtain ⟨K,hK,z,hz,hz',h₃⟩ := mix_level hc hc₀
    (F := fun k => ∑ i ∈ I, ∑ j ∈ J, ∑ l ∈ D, d l*line p i j k l)
    (fun k _ => sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun l hl =>
      mul_nonneg (hd₀ l hl) (hline i j k l))
  obtain ⟨T,hT,w,hw,hw',h₄⟩ := mix_level hd hd₀
    (F := fun l => ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, line p i j k l)
    (fun l _ => sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
      hline i j k l)
  simp only [mul_sum, sum_comm (s:=B) (t:=I), sum_comm (s:=J) (t:=I)] at h₂
  simp only [mul_sum, sum_comm (s:=C) (t:=I), sum_comm (s:=K) (t:=I),
    sum_comm (s:=C) (t:=J), sum_comm (s:=K) (t:=J)] at h₃
  simp only [mul_sum, sum_comm (s:=D) (t:=I), sum_comm (s:=T) (t:=I),
    sum_comm (s:=D) (t:=J), sum_comm (s:=T) (t:=J),
    sum_comm (s:=D) (t:=K), sum_comm (s:=T) (t:=K)] at h₄
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hfac : 0 ≤ mixFactor p := by unfold mixFactor; positivity
  conv_rhs at h₂ => simp only [← mul_sum]
  conv_rhs at h₂ => rhs; simp only [mul_sum]
  conv_rhs at h₃ => simp only [← mul_sum]
  conv_rhs at h₄ => simp only [← mul_sum]
  have hL := h₁.trans (mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left
      (h₃.trans (mul_le_mul_of_nonneg_left
        (h₄.trans (mul_le_mul_of_nonneg_left (hu I hI J hJ K hK T hT)
          (mul_nonneg hfac hw))) (mul_nonneg hfac hz))) (mul_nonneg hfac hy))) (mul_nonneg hfac hx))
  conv_lhs at hL => simp only [mul_sum, ← mul_assoc]
  refine hL.trans ?_
  have h34 : (1:ℝ) ≤ 4/3 := by norm_num
  have h43 : (0:ℝ) ≤ 3/4 := by norm_num
  have hr : (4/3 : ℝ) * (3/4) = 1 := by norm_num
  have hx₁ := level_norm hx h34 h43 hr hx'
  have hy₁ := level_norm hy h34 h43 hr hy'
  have hz₁ := level_norm hz h34 h43 hr hz'
  have hw₁ := level_norm hw one_le_two (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) hw'
  simp only [Real.rpow_two] at hw₁
  have hx₂ := level_one hx'
  have hy₂ := level_one hy'
  have hz₂ := level_one hz'
  have hw₂ := level_one hw'
  have mul4 {a b c d a₁ b₁ c₁ d₁ : ℝ} (ha : a ≤ a₁) (hb : b ≤ b₁) (hc : c ≤ c₁)
      (hd : d ≤ d₁) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hc₀ : 0 ≤ c) (hd₀ : 0 ≤ d) :
      a*b*c*d ≤ a₁*b₁*c₁*d₁ := by
    have := ha₀.trans ha
    have := hb₀.trans hb
    have := hc₀.trans hc
    gcongr
  calc
    _ = mixLoss p *
        ((x * (I.card:ℝ)^(3/4:ℝ)) * (y * (J.card:ℝ)^(3/4:ℝ)) *
          (z * (K.card:ℝ)^(3/4:ℝ)) * (w * (T.card:ℝ)^(1/2:ℝ)) +
          (x * I.card) * (y * J.card) * (z * K.card) * (w * T.card) / (p:ℝ)) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ (I.card:ℝ) * J.card) (Nat.cast_nonneg _),
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      unfold mixLoss
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by unfold mixLoss; positivity)
      · exact mul4 hx₁ hy₁ hz₁ hw₁ (by positivity) (by positivity) (by positivity) (by positivity)
      · exact div_le_div_of_nonneg_right
          (mul4 hx₂ hy₂ hz₂ hw₂ (by positivity) (by positivity) (by positivity) (by positivity)) hp₀.le

#print axioms weighted_line
end
end SmoothEnergy.Tree

set_option autoImplicit false
namespace SmoothEnergy.Tree.Mix
open Finset

/-- The weighted local estimate on standard representatives, with the two factors nonzero. -/
def Input (p : ℕ) (L : ℝ) : Prop :=
  ∀ (A B C D : Finset ℕ), A ⊆ range p → B ⊆ range p → C ⊆ range p → D ⊆ range p →
    0 ∉ A → 0 ∉ B → ∀ a b c d : ℕ → ℝ, (∀ i ∈ A, 0 ≤ a i) → (∀ i ∈ B, 0 ≤ b i) →
    (∀ i ∈ C, 0 ≤ c i) → (∀ i ∈ D, 0 ≤ d i) →
    ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, ∑ l ∈ D, a i*b j*c k*d l*line p i j k l ≤
    L *
      ((∑ i ∈ A, (a i)^(4/3:ℝ))^(3/4:ℝ) * (∑ i ∈ B, (b i)^(4/3:ℝ))^(3/4:ℝ) *
        (∑ i ∈ C, (c i)^(4/3:ℝ))^(3/4:ℝ) * (∑ i ∈ D, (d i)^2)^(1/2:ℝ) +
        (∑ i ∈ A, a i)*(∑ i ∈ B, b i)*(∑ i ∈ C, c i)*(∑ i ∈ D, d i)/(p:ℝ))

theorem input {p : ℕ} (hp : p.Prime) : Input p (mixLoss p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro A B C D hA hB hC hD h₀A h₀B a b c d ha hb hc hd
  have hcard {S : Finset ℕ} (hS : S ⊆ range p) : S.card ≤ p :=
    (card_le_card hS).trans_eq (card_range p)
  refine weighted_line hp.pos A B C D (hcard hA) (hcard hB) (hcard hC) (hcard hD)
    a b c d ha hb hc hd ?_
  intro I hI J hJ K hK T hT
  have hinj {S : Finset ℕ} (hS : S ⊆ range p) :
      Set.InjOn (fun i : ℕ => (i : ZMod p)) S := by
    intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp (hS hi)),
      ZMod.val_natCast_of_lt (mem_range.mp (hS hj))] using congrArg ZMod.val he
  have hnz {S U : Finset ℕ} (hs : S ⊆ U) (hu : U ⊆ range p) (hz : 0 ∉ U) :
      (0 : ZMod p) ∉ S.image (fun i : ℕ => (i : ZMod p)) := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.mp h
    have hi₀ : i = 0 := by
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp (hu (hs hi))), ZMod.val_zero]
        using congrArg ZMod.val he
    exact hz (hi₀ ▸ hs hi)
  rw [line_sum_eq (hI.trans hA) (hJ.trans hB) (hK.trans hC) (hT.trans hD)]
  simpa only [card_image_of_injOn (hinj (hI.trans hA)), card_image_of_injOn (hinj (hJ.trans hB)),
    card_image_of_injOn (hinj (hK.trans hC)), card_image_of_injOn (hinj (hT.trans hD))] using
    prime_mix _ _ (K.image fun i : ℕ => (i : ZMod p)) (T.image fun i : ℕ => (i : ZMod p))
      (hnz hI hA h₀A) (hnz hJ hB h₀B)

end SmoothEnergy.Tree.Mix

/-! Iterating an asymmetric prime estimate without independent residue coordinates. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Mix
open Finset

variable {H A B C D : Finset ℕ} {p : ℕ} {ps : List ℕ} {F a b c d L : ℝ}
theorem mul4 {x y z w u v s t : ℝ} (hx : x ≤ u) (hy : y ≤ v)
    (hz : z ≤ s) (hw : w ≤ t) (h₁ : 0 ≤ x) (h₂ : 0 ≤ y) (h₃ : 0 ≤ z) (h₄ : 0 ≤ w) :
    x*y*z*w ≤ u*v*s*t := by
  have := h₁.trans hx
  have := h₂.trans hy
  have := h₃.trans hz
  gcongr

noncomputable def localFactor (p : ℕ) := 2 * mixLoss p

theorem local_nonneg (p : ℕ) : 0 ≤ localFactor p := by
  unfold localFactor mixLoss
  positivity

theorem prod_nonneg (ps : List ℕ) : 0 ≤ (ps.map localFactor).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
  exact local_nonneg r

def Avoid (H : Finset ℕ) (ps : List ℕ) := ∀ p ∈ ps, 0 ∉ residues H p

theorem Avoid.child (h : Avoid H (p::ps)) (i : ℕ) : Avoid (fiber H p i) ps := by
  intro t ht hzero
  exact h t (List.mem_cons_of_mem _ ht) (image_subset_image (filter_subset _ _) hzero)

end SmoothEnergy.Tree.Mix

/-! Separate projection scales for the three inputs and the output. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Exact
open Finset

noncomputable def scale (t : ℝ) (p : ℕ) : ℝ := max 1 ((p:ℝ)^t)

theorem scale_pos (t : ℝ) (p : ℕ) : 0 < scale t p := by
  unfold scale
  exact lt_of_lt_of_le one_pos (le_max_left _ _)

theorem scale_eq {p : ℕ} (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) :
    scale t p = (p:ℝ)^t := by
  unfold scale
  exact max_eq_right (Real.one_le_rpow (by exact_mod_cast hp : (1:ℝ) ≤ p) ht)

noncomputable def norm (t e F : ℝ) (H : Finset ℕ) (ps : List ℕ) :=
  (H.card:ℝ)^(1-e) * (F * capacity (scale t) H ps)^e

noncomputable def child (t e F : ℝ) (H : Finset ℕ) (p : ℕ) (ps : List ℕ) (i : ℕ) :=
  norm t e F (fiber H p i) ps

variable {t e F : ℝ} {H : Finset ℕ} {p : ℕ} {ps : List ℕ}

theorem norm_nonneg (hF : 0 ≤ F) : 0 ≤ norm t e F H ps :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (mul_nonneg hF (capacity_nonneg (scale_pos t))) _)

theorem child_nonneg (hF : 0 ≤ F) (i : ℕ) : 0 ≤ child t e F H p ps i := norm_nonneg hF

private theorem fiber_sum (H : Finset ℕ) (p : ℕ) :
    ∑ i ∈ residues H p, ((fiber H p i).card:ℝ) ≤ H.card := by
  unfold fiber
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_filter_le _ _)

/-- The sparse part of the prime estimate only needs an individual bound
on each child projection weight. -/
theorem child_power (he : 0 < e) (he' : e < 1) (hF : 0 ≤ F) :
    (∑ i ∈ residues H p, (child t e F H p ps i)^((1-e)⁻¹:ℝ))^(1-e) ≤
      norm t e F H (p::ps) := by
  let C := F * capacity (scale t) H (p::ps)
  have hC : 0 ≤ C := mul_nonneg hF (capacity_nonneg (scale_pos t))
  have h := sub_pos.mpr he'
  have hb : ∑ i ∈ residues H p, (child t e F H p ps i)^((1-e)⁻¹:ℝ) ≤
      (H.card:ℝ) * (C^e)^((1-e)⁻¹:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (fiber_sum H p) (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hc := mul_le_mul_of_nonneg_left (capacity_child_le (H:=H) (ps:=ps) (p:=p) (r:=i)
      (scale_pos t)) hF
    unfold child norm
    rw [Real.mul_rpow (by positivity)
      (Real.rpow_nonneg (mul_nonneg hF (capacity_nonneg (scale_pos t))) _),
      ← Real.rpow_mul (by positivity),mul_inv_cancel₀ h.ne',Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg hF (capacity_nonneg (scale_pos t))) _)
      (Real.rpow_le_rpow (mul_nonneg hF (capacity_nonneg (scale_pos t))) hc he.le)
      (by positivity)) (by positivity)
  have hs := sum_nonneg (s:=residues H p) fun i _ =>
    Real.rpow_nonneg (child_nonneg (e:=e) (t:=t) (H:=H) (p:=p) (ps:=ps) hF i) ((1-e)⁻¹:ℝ)
  refine (Real.rpow_le_rpow hs hb h.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_inv_rpow (by positivity) h.ne']
  rfl

/-- Hölder charges the average-density term to the sum of child capacities. -/
theorem child_total (he : 0 < e) (he' : e < 1) (hF : 0 ≤ F) :
    (∑ i ∈ residues H p, child t e F H p ps i) ≤ (scale t p)^e * norm t e F H (p::ps) := by
  let a := fun i => ((fiber H p i).card:ℝ)
  let b := fun i => F * capacity (scale t) (fiber H p i) ps
  have ha (i : ℕ) : 0 ≤ a i := by unfold a; positivity
  have hb (i : ℕ) : 0 ≤ b i := mul_nonneg hF (capacity_nonneg (scale_pos t))
  have h := sub_pos.mpr he'
  have hc : ((1-e)⁻¹:ℝ).HolderConjugate e⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ h).mpr (sub_lt_self _ he),by simp⟩
  have ht := Real.inner_le_Lp_mul_Lq_of_nonneg (residues H p) hc
    (f:=fun i => (a i)^(1-e)) (g:=fun i => (b i)^e)
    (fun i _ => Real.rpow_nonneg (ha i) _) (fun i _ => Real.rpow_nonneg (hb i) _)
  have pow (x : ℝ) (hx : 0 ≤ x) (z : ℝ) (hz : 0 < z) : (x^z)^z⁻¹ = x := by
    rw [← Real.rpow_mul hx,mul_inv_cancel₀ hz.ne',Real.rpow_one]
  simp only [fun i => pow _ (ha i) _ h,fun i => pow _ (hb i) _ he,one_div,inv_inv] at ht
  refine ht.trans ?_
  have hcap : ∑ i ∈ residues H p, b i ≤ scale t p * (F * capacity (scale t) H (p::ps)) := by
    unfold b
    rw [← mul_sum,mul_left_comm (scale t p)]
    exact mul_le_mul_of_nonneg_left (sum_capacity_child_le (scale_pos t)) hF
  refine (mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun i _ => ha i)
    (fiber_sum H p) h.le) (Real.rpow_le_rpow (sum_nonneg fun i _ => hb i) hcap he.le)
    (Real.rpow_nonneg (sum_nonneg fun i _ => hb i) _) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow ((scale_pos t) p).le (mul_nonneg hF (capacity_nonneg (scale_pos t)))]
  unfold norm
  ring

theorem nil_le (he : 0 < e) (he' : e < 1) (hF : 0 ≤ F) (h : Bounded H [] F) :
    (H.card:ℝ) ≤ norm t e F H [] := by
  by_cases hh : H.Nonempty
  · have hc := one_le_capacity_nil (scale t) hh
    obtain ⟨x,hx⟩ := hh
    have hs : (H.card : ℝ) ≤ F := by simpa using h x hx
    have hle := hs.trans (le_mul_of_one_le_right hF hc)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Nat.cast_nonneg _) hle he.le) (Real.rpow_nonneg (Nat.cast_nonneg H.card) (1-e)))
    rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg H.card) (sub_nonneg.mpr he'.le) he.le,
      sub_add_cancel,Real.rpow_one]
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
  exact norm_nonneg hF

end SmoothEnergy.Tree.Exact

/-! Iterating an asymmetric prime estimate without independent residue coordinates. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Exact
open Finset Mix

variable {H A B C D : Finset ℕ} {p : ℕ} {ps : List ℕ} {F a b c d L : ℝ}

private theorem three (h : 0 ≤ F) :
    (∑ i ∈ residues H p, (child 1 (1/4) F H p ps i)^(4/3:ℝ))^(3/4:ℝ) ≤
      norm 1 (1/4) F H (p::ps) := by
  have hu := child_power (H:=H) (p:=p) (ps:=ps) (e:=1/4) (t:=1) (by norm_num) (by norm_num) h
  rw [show (1:ℝ)-1/4=3/4 by norm_num,show ((3/4:ℝ)⁻¹)=4/3 by norm_num] at hu
  exact hu

private theorem two (h : 0 ≤ F) :
    (∑ i ∈ residues H p, (child (1/2) (1/2) F H p ps i)^2)^(1/2:ℝ) ≤
      norm (1/2) (1/2) F H (p::ps) := by
  have hu := child_power (H:=H) (p:=p) (ps:=ps) (e:=1/2) (t:=1/2) (by norm_num) (by norm_num) h
  rw [show (1:ℝ)-1/2=1/2 by norm_num,show ((1/2:ℝ)⁻¹)=2 by norm_num] at hu
  simpa only [Real.rpow_two] using hu

private theorem inside (H : Finset ℕ) (hp : 0 < p) : residues H p ⊆ range p := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hp)

private theorem balance (hp : 0 < p) :
    scale 1 p^(1/4:ℝ)*a * (scale 1 p^(1/4:ℝ)*b) * (scale 1 p^(1/4:ℝ)*c) *
      (scale (1/2) p^(1/2:ℝ)*d) / (p:ℝ) = a*b*c*d := by
  have he : (scale 1 p^(1/4:ℝ))^3 * scale (1/2) p^(1/2:ℝ) = p := by
    rw [← Real.rpow_mul_natCast (scale_pos 1 p).le,scale_eq hp zero_le_one, Real.rpow_one,
      scale_eq hp (by norm_num : (0:ℝ) ≤ 1/2),← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    norm_num
  rw [div_eq_iff (Nat.cast_pos.mpr hp).ne']
  conv_rhs => rw [← he]
  ring

private theorem head (hp : 0 < p) (hL : 0 ≤ L) (hin : Input p L)
    (hu : 0 ∉ residues A p) (hv : 0 ∉ residues B p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∑ i ∈ residues A p, ∑ j ∈ residues B p, ∑ k ∈ residues C p, ∑ l ∈ residues D p,
      child 1 (1/4) a A p ps i * child 1 (1/4) b B p ps j *
        child 1 (1/4) c C p ps k * child (1/2) (1/2) d D p ps l * line p i j k l ≤
    norm 1 (1/4) a A (p::ps) * norm 1 (1/4) b B (p::ps) * norm 1 (1/4) c C (p::ps) *
      norm (1/2) (1/2) d D (p::ps) * (2*L) := by
  refine (hin _ _ _ _ (inside _ hp) (inside _ hp) (inside _ hp) (inside _ hp) hu hv
    (child 1 (1/4) a A p ps) (child 1 (1/4) b B p ps) (child 1 (1/4) c C p ps) (child (1/2) (1/2) d D p ps)
    (fun i _ => child_nonneg ha i) (fun i _ => child_nonneg hb i)
    (fun i _ => child_nonneg hc i) (fun i _ => child_nonneg hd i)).trans ?_
  rw [mul_comm _ (2*L),mul_comm 2,mul_assoc L 2, two_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL
  · refine mul4 (three ha) (three hb) (three hc) (two hd) ?_ ?_ ?_ ?_
    all_goals apply Real.rpow_nonneg; apply sum_nonneg; intro i _
    · exact Real.rpow_nonneg (child_nonneg ha i) _
    · exact Real.rpow_nonneg (child_nonneg hb i) _
    · exact Real.rpow_nonneg (child_nonneg hc i) _
    · positivity
  · refine le_trans ?_ (balance hp).le
    refine div_le_div_of_nonneg_right (mul4
      (child_total (by norm_num) (by norm_num) ha)
      (child_total (by norm_num) (by norm_num) hb)
      (child_total (by norm_num) (by norm_num) hc)
      (child_total (by norm_num) (by norm_num) hd)
      (sum_nonneg fun i _ => child_nonneg ha i) (sum_nonneg fun i _ => child_nonneg hb i)
      (sum_nonneg fun i _ => child_nonneg hc i) (sum_nonneg fun i _ => child_nonneg hd i))
        (by positivity)

/-- Rectangular estimates multiply over the prime coordinates. -/
theorem tensor (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : ∀ p ∈ ps, p.Prime) (hu : Avoid A ps) (hv : Avoid B ps)
    (hA : Bounded A ps a) (hB : Bounded B ps b) (hC : Bounded C ps c)
    (hD : Bounded D ps d) :
    ((solutions A B C D ps).card : ℝ) ≤
      norm 1 (1/4) a A ps * norm 1 (1/4) b B ps * norm 1 (1/4) c C ps *
      norm (1/2) (1/2) d D ps * (ps.map localFactor).prod := by
  induction ps generalizing A B C D with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one]
    apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
    simp only [card_product,Nat.cast_mul,← mul_assoc]
    exact mul4 (nil_le (by norm_num) (by norm_num) ha hA)
      (nil_le (by norm_num) (by norm_num) hb hB)
      (nil_le (by norm_num) (by norm_num) hc hC)
      (nil_le (by norm_num) (by norm_num) hd hD)
      (by positivity) (by positivity) (by positivity) (by positivity)
  | cons p ps ih =>
    have hp := hs p List.mem_cons_self
    have hw := head (C:=C) (D:=D) (ps:=ps) hp.pos (by unfold mixLoss; positivity : 0 ≤ mixLoss p) (input hp)
      (hu p List.mem_cons_self) (hv p List.mem_cons_self) ha hb hc hd
    rw [List.map_cons,List.prod_cons,← mul_assoc _ (localFactor p)]
    refine (step_count A B C D p ps).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hw (Mix.prod_nonneg _)))
    simp only [sum_mul]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
      sum_le_sum fun l _ => ?_
    rw [mul_right_comm _ (line p i j k l)]
    exact mul_le_mul_of_nonneg_right
      (ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
        (hu.child i) (hv.child j) (hA.child i) (hB.child j) (hC.child k) (hD.child l))
      (by unfold line; split <;> norm_num)

#print axioms tensor

end SmoothEnergy.Tree.Exact

/-! Averaging the full reciprocal class size by counting divisors of differences. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Exact
open Finset

noncomputable def weight (H : Finset ℕ) (q l x : ℕ) : ℝ :=
  ((fiber H q (x%q)).card:ℝ) * ((H.card:ℝ)*(l:ℝ)^(-(1/2:ℝ))/(fiber H l (x%l)).card)

noncomputable def total (H : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ l ∈ q.divisors, ∑ x ∈ H, weight H q l x

private noncomputable def base (H : Finset ℕ) (l x : ℕ) : ℝ :=
  (H.card:ℝ)*(l:ℝ)^(-(1/2:ℝ))/(fiber H l (x%l)).card

/-- Every occupied class contributes exactly the same total on the diagonal. -/
private theorem diagonal (H : Finset ℕ) {l t : ℕ} (hl : 0 < l) (ht : l ≤ t) :
    ∑ x ∈ H, base H l x ≤ (H.card:ℝ) * (t:ℝ)^(1/2:ℝ) := by
  have hs : ∀ x ∈ H, x%l ∈ residues H l := fun _ h => mem_image_of_mem _ h
  have h₀ : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have h₁ : 0 < Real.sqrt (l:ℝ) := Real.sqrt_pos.mpr h₀
  calc
    _ = ∑ _i ∈ residues H l, (H.card:ℝ)*(l:ℝ)^(-(1/2:ℝ)) := by
      rw [← sum_fiberwise_of_maps_to hs]
      refine sum_congr rfl fun i hi => ?_
      have hF : 0 < ((fiber H l i).card : ℝ) :=
        Nat.cast_pos.mpr (card_pos.mpr (fiber_nonempty hi))
      change ∑ x ∈ fiber H l i, base H l x = _
      refine (sum_congr rfl (g := fun _ => (H.card:ℝ)*(l:ℝ)^(-(1/2:ℝ))/
        (fiber H l i).card) (fun x hx => ?_)).trans ?_
      · unfold base
        rw [(mem_filter.mp hx).2]
      rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hF.ne']
    _ ≤ (l:ℝ) * ((H.card:ℝ)*(l:ℝ)^(-(1/2:ℝ))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (residues_card_le H hl)) (by positivity)
    _ = (H.card:ℝ) * Real.sqrt l := by
      rw [Real.rpow_neg h₀.le, ← Real.sqrt_eq_rpow]
      field_simp
      rw [Real.sq_sqrt h₀.le,mul_comm]
    _ ≤ _ := by
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr ht)) (by positivity)

/-- With the centre removed, each neighbouring point contributes to at most
the number of divisors of a positive difference at most X. -/
private theorem neighbours {X l : ℕ} {H M : Finset ℕ} {E : ℝ}
    (hH : ∀ x ∈ H, x ≤ X) (hl : ∀ q ∈ M, l ∣ q) (he : 1 ≤ E)
    (hd : ∀ z : ℕ, 0 < z → z ≤ X → (z.divisors.card:ℝ) ≤ E)
    (x : ℕ) (hx : x ∈ H) :
    ∑ q ∈ M, (((fiber H q (x%q)).erase x).card : ℝ) ≤
      ((fiber H l (x%l)).card:ℝ) * E := by
  have ht (q : ℕ) (hq : q ∈ M) :
      (fiber H q (x%q)).erase x =
        (fiber H l (x%l)).filter (fun z => z ≠ x ∧ z%q = x%q) := by
    ext z
    simp only [fiber,mem_erase,mem_filter]
    exact ⟨fun h => ⟨⟨h.2.1,Nat.ModEq.of_dvd (hl q hq) h.2.2⟩,h.1,h.2.2⟩,
      fun h => ⟨h.2.1,h.1.1,h.2.2⟩⟩
  calc
    _ = ∑ z ∈ fiber H l (x%l),
        ((M.filter fun q => z ≠ x ∧ z%q = x%q).card:ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      congr 1
      refine (sum_congr rfl (fun q hq => congrArg Finset.card (ht q hq))).trans ?_
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _z ∈ fiber H l (x%l), E := by
      refine sum_le_sum fun z hz => ?_
      have hx' := hH x hx
      have hz' := hH z (mem_filter.mp hz).1
      rcases lt_trichotomy z x with h|rfl|h
      · refine (Nat.cast_le.mpr (card_le_card ?_)).trans
          (hd (x-z) (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans hx'))
        exact fun _ hq => Nat.mem_divisors.mpr
          ⟨(Nat.modEq_iff_dvd' h.le).mp (mem_filter.mp hq).2.2,(Nat.sub_pos_of_lt h).ne'⟩
      · simpa using zero_le_one.trans he
      refine (Nat.cast_le.mpr (card_le_card ?_)).trans
        (hd (z-x) (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans hz'))
      exact fun _ hq => Nat.mem_divisors.mpr
        ⟨(Nat.modEq_iff_dvd' h.le).mp (mem_filter.mp hq).2.2.symm,(Nat.sub_pos_of_lt h).ne'⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private noncomputable def off (H : Finset ℕ) (q l : ℕ) :=
  ∑ x ∈ H, (((fiber H q (x%q)).erase x).card : ℝ) * base H l x

private theorem off_sum {X l : ℕ} {H M : Finset ℕ} {E : ℝ}
    (hH : ∀ x ∈ H, x ≤ X) (hl : ∀ q ∈ M, l ∣ q) (he : 1 ≤ E)
    (hd : ∀ z : ℕ, 0 < z → z ≤ X → (z.divisors.card:ℝ) ≤ E) :
    ∑ q ∈ M, off H q l ≤ (H.card:ℝ)^2 * E * (l:ℝ)^(-(1/2:ℝ)) := by
  unfold off
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ H, E * ((H.card:ℝ)*(l:ℝ)^(-(1/2:ℝ))) := by
      refine sum_le_sum fun x hx => ?_
      rw [← sum_mul]
      have hc : 0 < ((fiber H l (x%l)).card : ℝ) :=
        Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
      refine (mul_le_mul_of_nonneg_right (neighbours hH hl he hd x hx)
        (show 0 ≤ base H l x by unfold base; positivity)).trans_eq ?_
      unfold base
      field_simp
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

private theorem split_total (H : Finset ℕ) (q : ℕ) :
    total H q = (∑ l ∈ q.divisors, off H q l) + ∑ l ∈ q.divisors, ∑ x ∈ H, base H l x := by
  unfold total off
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hh : x ∈ fiber H q (x%q) := mem_filter.mpr ⟨hx,rfl⟩
  change ((fiber H q (x%q)).card : ℝ) * base H l x = _
  rw [← card_erase_add_one hh, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem regroup {X Q y : ℕ} (h : Q*y ≤ X) :
    ∑ q ∈ sfmods Q y, ∑ l ∈ q.divisors, off (sm X y) q l =
      ∑ l ∈ sm X y, ∑ q ∈ (sfmods Q y).filter (l ∣ ·), off (sm X y) q l := by
  simp only [sum_filter]
  rw [sum_comm (s := sm X y) (t := sfmods Q y)]
  refine sum_congr rfl fun q hq => ?_
  have hq' : q ∈ sm (Q*y) y := (mem_filter.mp (mem_filter.mp hq).1).1
  have hpos : 0 < q := (mem_sm.mp hq').1.1
  have hle := (mem_sm.mp hq').1.2.trans h
  have hdiv : q.divisors = (sm X y).filter (· ∣ q) := by
    ext l
    rw [Nat.mem_divisors, mem_filter]
    exact ⟨fun hd => ⟨mem_sm_of_dvd hq' hd.1 ((Nat.le_of_dvd hpos hd.1).trans hle), hd.1⟩,
      fun hl => ⟨hl.2, hpos.ne'⟩⟩
  rw [hdiv, sum_filter]

/-- The off-diagonal term is bounded by the divisor function alone.
The diagonal term pays for one contribution per occupied class. -/
theorem total_sum {X Q y : ℕ} {E : ℝ} (hQ : 0 < Q) (hy : 0 < y)
    (hsize : Q*y ≤ X) (he : 1 ≤ E)
    (hc : ∀ Z : ℕ, Z ≤ X → ((sm Z y).card : ℝ) ≤ (Z:ℝ)^(1/2:ℝ) * E)
    (hd : ∀ z : ℕ, 0 < z → z ≤ X → (z.divisors.card:ℝ) ≤ E)
    (hs : ∑ l ∈ sm X y, (l:ℝ)^(-(1/2:ℝ)) ≤ E) :
    ∑ q ∈ sfmods Q y, total (sm X y) q ≤
      (((sm X y).card:ℝ)^2 + ((sm X y).card:ℝ)*((Q*y:ℕ):ℝ))*E^2 := by
  have he₀ := zero_lt_one.trans_le he
  have ht : 0 < ((Q*y:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hQ hy)
  simp only [split_total,sum_add_distrib]
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [regroup hsize]
    calc
      _ ≤ ∑ l ∈ sm X y, ((sm X y).card:ℝ)^2 * E * (l:ℝ)^(-(1/2:ℝ)) :=
        sum_le_sum fun _ _ => off_sum (fun _ h => (mem_sm.mp h).1.2)
          (fun _ h => (mem_filter.mp h).2) he hd
      _ ≤ _ := by
        rw [← mul_sum,sq E,← mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hm : ((sfmods Q y).card:ℝ) ≤ ((Q*y:ℕ):ℝ)^(1/2:ℝ) * E := by
    refine (Nat.cast_le.mpr (card_le_card ?_)).trans (hc _ hsize)
    exact fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  calc
    _ ≤ ∑ _q ∈ sfmods Q y, E * (((sm X y).card:ℝ) * ((Q*y:ℕ):ℝ)^(1/2:ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      have hqs : q ∈ sm (Q*y) y := (mem_filter.mp (mem_filter.mp hq).1).1
      obtain ⟨hp,hb⟩ := (mem_sm.mp hqs).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd q hp (hb.trans hsize)) (by positivity))
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun l hl => diagonal _ (Nat.pos_of_mem_divisors hl)
        ((Nat.le_of_dvd hp (Nat.mem_divisors.mp hl).1).trans hb)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
      rw [← Real.sqrt_eq_rpow]
      have hx := Real.sq_sqrt ht.le
      linear_combination ((sm X y).card:ℝ) * E^2 * hx

#print axioms total_sum
end SmoothEnergy.Tree.Exact

namespace SmoothEnergy.Tree.Mix
open Finset
theorem avoid_units (H : Finset ℕ) (q : ℕ) :
    Avoid (units H q) q.primeFactors.toList := by
  intro p hp h
  obtain ⟨x,hx,he⟩ := mem_image.mp h
  have hd := Nat.dvd_of_mem_primeFactors (mem_toList.mp hp)
  have hc := (mem_filter.mp hx).2.of_dvd_right hd
  exact (Nat.prime_of_mem_primeFactors (mem_toList.mp hp)).not_dvd_one
    (hc ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (dvd_refl p) : p ∣ 1)

end SmoothEnergy.Tree.Mix

/-! Group the points by the size of their q-class and the largest normalized
reciprocal density among its projections. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Exact
open Finset
open scoped Classical

noncomputable def block (H : Finset ℕ) (q : ℕ) (ij : ℕ × ℕ) : Finset ℕ :=
  (Good (1-1/2) H q ((2:ℝ)^ij.1)).filter fun x =>
    ((fiber H q (x%q)).card : ℝ) ≤ 2 * (2:ℝ)^ij.2 ∧
    ∃ l ∈ q.divisors, (2:ℝ)^ij.1 * (2:ℝ)^ij.2 ≤ 2 * weight H q l x

theorem block_data (H : Finset ℕ) {q : ℕ} (hq : Squarefree q) (ij : ℕ × ℕ) :
    block H q ij ⊆ H ∧ block H q ij ⊆ Good (1-1/2) H q ((2:ℝ)^ij.1) ∧
    Bounded (block H q ij) q.primeFactors.toList (2 * (2:ℝ)^ij.2) ∧
    ∀ x ∈ block H q ij, ∃ l ∈ q.divisors,
      (2:ℝ)^ij.1 * (2:ℝ)^ij.2 ≤ 2 * weight H q l x := by
  have hb : block H q ij ⊆ H := fun _ h => (mem_Good.mp (mem_filter.mp h).1).1
  refine ⟨hb, filter_subset _ _, ?_, fun _ h => (mem_filter.mp h).2.2⟩
  intro x hx
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans (mem_filter.mp hx).2.1
  intro y hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hb hy, modEq_of_primes hq he⟩

private theorem log_bound (X : ℕ) : (X : ℝ) ≤ (2:ℝ)^(Nat.log 2 X + 1) := by
  exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two X).le

private theorem choose_index {H : Finset ℕ} {q X : ℕ} (hq : Squarefree q)
    (hX : H.card ≤ X) (x : ℕ) (hx : x ∈ H) :
    ∃ i ∈ range (Nat.log 2 X + 2), x ∈ Good (1-1/2) H q ((2:ℝ)^i) ∧
      ∃ l ∈ q.divisors, (2:ℝ)^i ≤ 2 *
        ((H.card:ℝ) * (l:ℝ)^(-(1/2:ℝ)) / (fiber H l (x%l)).card) := by
  let D (l : ℕ) := (H.card:ℝ) * (l:ℝ)^(-(1/2:ℝ)) / (fiber H l (x%l)).card
  let P (i : ℕ) := ∀ l ∈ q.divisors, D l ≤ (2:ℝ)^i
  have hF (l : ℕ) : 1 ≤ ((fiber H l (x%l)).card : ℝ) :=
    Nat.one_le_cast.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩)
  have htop : P (Nat.log 2 X + 1) := by
    intro l hl
    have hl₁ : (1:ℝ) ≤ l := Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hl)
    apply le_trans _ (log_bound X)
    refine le_trans ?_ (Nat.cast_le.mpr hX)
    have hh : (l:ℝ)^(-(1/2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl₁ (by norm_num)
    unfold D
    exact (div_le_self (by positivity) (hF l)).trans
      (mul_le_of_le_one_right (by positivity) hh)
  have he : ∃ i, P i := ⟨_,htop⟩
  let i := Nat.find he
  refine ⟨i, mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' he htop)), ?_, ?_⟩
  · refine mem_Good.mpr ⟨hx,fun l hd => ?_⟩
    have hd' : l ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd,hq.ne_zero⟩
    have ht := (div_le_iff₀ (zero_lt_one.trans_le (hF l))).mp (Nat.find_spec he l hd')
    unfold heavy
    rw [show (1-1/2:ℝ) = 1/2 by norm_num,div_le_iff₀ (by positivity),
      mul_comm ((fiber H l (x%l)).card : ℝ)]
    exact ht
  cases hi : i with
  | zero =>
    refine ⟨1,Nat.mem_divisors.mpr ⟨one_dvd q,hq.ne_zero⟩,?_⟩
    have hcard : (H.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)).ne'
    simp [fiber,Nat.mod_one,hcard]
  | succ j =>
    have hbad : ¬ P j := Nat.find_min he (by change j < i; omega)
    unfold P at hbad
    push Not at hbad
    obtain ⟨l,hl,ht⟩ := hbad
    refine ⟨l,hl,?_⟩
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left ht.le zero_le_two

theorem block_cover {H : Finset ℕ} {q X : ℕ} (hq : Squarefree q) (hX : H.card ≤ X)
    (x : ℕ) (hx : x ∈ H) :
    ∃ ij ∈ (range (Nat.log 2 X + 2)) ×ˢ (range (Nat.log 2 X + 2)), x ∈ block H q ij := by
  obtain ⟨i,hi,hg,l,hl,ht⟩ := choose_index hq hX x hx
  let m := (fiber H q (x%q)).card
  have hm : 0 < m := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  let j := Nat.log 2 m
  have hj : j ≤ Nat.log 2 X := Nat.log_mono_right ((card_filter_le _ _).trans hX)
  refine ⟨(i,j), mem_product.mpr ⟨hi,mem_range.mpr (by omega : j < Nat.log 2 X + 2)⟩,
    mem_filter.mpr ⟨hg,?_,l,hl,?_⟩⟩
  · have h := (Nat.lt_pow_succ_log_self one_lt_two m).le
    rw [pow_succ'] at h
    exact_mod_cast h
  · have h : (2:ℝ)^j ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
    unfold weight
    have hh := mul_le_mul ht h (by positivity) (by positivity)
    rw [mul_right_comm, mul_assoc] at hh
    exact hh

#print axioms block_data
#print axioms block_cover

end SmoothEnergy.Tree.Exact

/-! Full scales on the three inputs and a square-root scale on the output. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Exact
open Finset

theorem weight_nn (H : Finset ℕ) (q l x : ℕ) : 0 ≤ weight H q l x := by
  unfold weight
  positivity

theorem total_nn (H : Finset ℕ) (q : ℕ) : 0 ≤ total H q :=
  sum_nonneg fun l _ => sum_nonneg fun x _ => weight_nn H q l x

theorem weighted_mass {H G : Finset ℕ} {q : ℕ} {J F : ℝ}
    (hg : G ⊆ H) (hw : ∀ x ∈ G, ∃ l ∈ q.divisors, J * F ≤ 2 * weight H q l x) :
    (G.card:ℝ) * (2 * F * J) ≤ 4 * total H q := by
  unfold total
  rw [sum_comm, mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg hg
    (fun x _ _ => mul_nonneg (by norm_num) (sum_nonneg fun l _ => weight_nn H q l x)))
  obtain ⟨l,hl,h⟩ := hw x hx
  have he := single_le_sum (f:=fun i => weight H q i x) (fun i _ => weight_nn H q i x) hl
  linarith

private theorem scale_prod (t : ℝ) (s : List ℕ) :
    (s.prod : ℝ)^t ≤ (s.map (scale t)).prod := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [List.prod_cons, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      List.map_cons, List.prod_cons]
    exact mul_le_mul (le_max_right _ _) ih (by positivity) (scale_pos t p).le

theorem input_cap (H : Finset ℕ) {q : ℕ} (hq : Squarefree q) :
    capacity (scale 1) H q.primeFactors.toList ≤ 2^q.primeFactors.toList.length * 1 := by
  apply capacity_le (scale_pos 1)
  intro s hs
  have hd : s.prod ∣ q := hs.prod_dvd_prod.trans (primeFactors_list_prod hq).dvd
  have hl := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq.ne_zero)
  have hp := scale_prod 1 s
  rw [Real.rpow_one] at hp
  rw [one_mul]
  exact (Nat.cast_le.mpr (residues_card_le H hl)).trans hp

theorem output_cap {H G : Finset ℕ} {q : ℕ} {J : ℝ} (hJ : 0 < J)
    (hq : Squarefree q) (hg : G ⊆ Good (1-1/2) H q J) :
    capacity (scale (1/2)) G q.primeFactors.toList ≤ 2^q.primeFactors.toList.length * J := by
  apply capacity_le (scale_pos (1/2))
  intro s hs
  have hd : s.prod ∣ q := hs.prod_dvd_prod.trans (primeFactors_list_prod hq).dvd
  have hl := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq.ne_zero)
  have h := (Nat.cast_le.mpr (card_le_card (image_subset_image hg))).trans
    (good_residues_le (α:=1-1/2) H hJ hl hd)
  rw [show (1-1/2:ℝ)=1/2 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_left (scale_prod _ s) hJ.le)

variable {q Q X y Z : ℕ}

private theorem fiber_mono (Z y : ℕ) {q Q : ℕ} (hq : Q ≤ q) (hQ : 0 < Q) :
    (1 + ((sm (Z*y/q) y).card : ℝ)) ≤ 1 + ((sm (Z*y/Q) y).card : ℝ) := by
  refine add_le_add le_rfl (Nat.cast_le.mpr (card_le_card fun t ht => ?_))
  exact mem_sm_of_dvd ht (dvd_refl t)
    ((mem_sm.mp ht).1.2.trans (Nat.div_le_div_left hq hQ))

noncomputable def box (Z y Q : ℕ) :=
  ((sm Z y).card:ℝ)^(1-1/4:ℝ) * (1+((sm (Z*y/Q) y).card:ℝ))^(1/4:ℝ)

theorem box_le {H : Finset ℕ} (hQ : 0 < Q) (hq : Squarefree q) (hle : Q ≤ q)
    (hu : H ⊆ sm Z y) :
    norm 1 (1/4) (1 + ((sm (Z*y/q) y).card:ℝ)) H q.primeFactors.toList ≤
      2^q.primeFactors.toList.length * box Z y Q := by
  have ht := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hu))
    (by norm_num : (0:ℝ) ≤ 1-1/4)
  have hc := input_cap H hq
  rw [mul_one] at hc
  have hp := capacity_nonneg (H:=H) (ps:=q.primeFactors.toList) (scale_pos 1)
  have hw := Real.rpow_le_rpow (mul_nonneg (by positivity) hp)
    (mul_le_mul (fiber_mono Z y hle hQ) hc hp (by positivity))
    (by norm_num : (0:ℝ) ≤ 1/4)
  refine (mul_le_mul ht hw (Real.rpow_nonneg
    (mul_nonneg (by positivity) hp) _) (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,box, mul_comm ((2:ℝ)^_)]
  have h₂ : (1:ℝ) ≤ 2^q.primeFactors.toList.length := one_le_pow₀ one_le_two
  have hpow := (Real.rpow_le_rpow_of_exponent_le h₂
    (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

theorem output_le {J F : ℝ} {H G : Finset ℕ}
    (hj : 0 < J) (hf : 0 ≤ F) (hq : Squarefree q)
    (hc : G ⊆ Good (1-1/2) H q J)
    (hw : (G.card:ℝ) * (F * J) ≤ 4 * total H q) :
    norm (1/2) (1/2) F G q.primeFactors.toList ≤
      2^q.primeFactors.toList.length * (4 * total H q)^(1/2:ℝ) := by
  let A : ℝ := 2^q.primeFactors.toList.length
  have hA : 1 ≤ A := one_le_pow₀ one_le_two
  have hA' := zero_le_one.trans hA
  have hm : (G.card:ℝ) * (F * capacity (scale (1/2)) G q.primeFactors.toList) ≤
      A * (4 * total H q) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (output_cap hj hq hc) hf)
      (Nat.cast_nonneg G.card)).trans ?_
    exact le_trans (le_of_eq (by ring) : (G.card:ℝ) * (F * (A * J)) ≤
      A * ((G.card:ℝ) * (F * J))) (mul_le_mul_of_nonneg_left hw hA')
  have ht := total_nn H q
  have hF := mul_nonneg hf (capacity_nonneg (H:=G) (ps:=q.primeFactors.toList) (scale_pos (1/2)))
  have heA := (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one A)
  unfold norm
  rw [show (1-1/2:ℝ)=1/2 by norm_num, ← Real.mul_rpow (Nat.cast_nonneg _) hF]
  refine (Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hF) hm (by norm_num)).trans ?_
  rw [Real.mul_rpow hA' (by positivity)]
  exact mul_le_mul_of_nonneg_right heA (by positivity)

end SmoothEnergy.Tree.Exact

/-! Only the output needs to be split into classes. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Exact
open Finset Mix

variable {q Q U V X y : ℕ} {b D : ℝ}

noncomputable def coeff (U V X y Q : ℕ) (D b : ℝ) :=
  box U y Q * box V y Q *
    box X y Q * (D * ((Q*y:ℕ):ℝ)^b)

theorem bounded_sm {Z : ℕ} {H : Finset ℕ} (hq : Squarefree q)
    (hh : H ⊆ sm Z y) :
    Bounded H q.primeFactors.toList (1 + ((sm (Z*y/q) y).card:ℝ)) := by
  intro x _
  have hb : (((sm Z y).filter fun z => z ≡ x [MOD q]).card : ℝ) ≤
      1 + (sm (Z*y/q) y).card := by
    exact_mod_cast card_sm_modEq_le Z y q x (Nat.pos_of_ne_zero hq.ne_zero)
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hb
  intro z hz
  obtain ⟨hg,he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hh hg,modEq_of_primes hq he⟩

theorem block_count (hQ : 0 < Q) (hd : 0 < D) (hb : 0 < b)
    (hprod : AllProducts localFactor D b) (hq : q ∈ sfmods Q y) (U V X : ℕ) (j : ℕ × ℕ) :
    ((solutions (units (sm U y) q) (units (sm V y) q)
      (sm X y) (block (sm X y) q j) q.primeFactors.toList).card : ℝ) ≤
    coeff U V X y Q D b * (4 * total (sm X y) q)^(1/2:ℝ) := by
  obtain ⟨hmod,hs⟩ := mem_filter.mp hq
  obtain ⟨hsq,hlo⟩ := mem_filter.mp hmod
  have hup := (mem_sm.mp hsq).1.2
  have hpr := (hprod q hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg q) (Nat.cast_le.mpr hup) hb.le) hd.le)
  have hu : units (sm U y) q ⊆ sm U y := filter_subset _ _
  have hv : units (sm V y) q ⊆ sm V y := filter_subset _ _
  have hx : sm X y ⊆ sm X y := Subset.rfl
  obtain ⟨hj,hjp,hjb,hjw⟩ := block_data (sm X y) hs j
  refine (tensor (by positivity) (by positivity) (by positivity) (by positivity)
    (fun _ h => Nat.prime_of_mem_primeFactors (mem_toList.mp h))
    (avoid_units _ _) (avoid_units _ _) (bounded_sm hs hu) (bounded_sm hs hv)
    (bounded_sm hs hx) hjb).trans ?_
  have h := mul4 (box_le hQ hs hlo hu) (box_le hQ hs hlo hv) (box_le hQ hs hlo hx)
    (output_le (by positivity) (by positivity) hs hjp (weighted_mass hj hjw))
    (norm_nonneg (by positivity)) (norm_nonneg (by positivity))
    (norm_nonneg (by positivity)) (norm_nonneg (by positivity))
  have ht := total_nn (sm X y) q
  refine (mul_le_mul_of_nonneg_right h (Mix.prod_nonneg _)).trans ?_
  unfold coeff
  rw [mul_right_comm _ (D * _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpr (by unfold box; positivity))
  rw [pow_mul]
  exact le_of_eq (by ring)

theorem modulus_count {E : ℝ} (hQ : 0 < Q) (hd : 0 < D) (hb : 0 < b)
    (hprod : AllProducts localFactor D b) (hq : q ∈ sfmods Q y) (U V X : ℕ)
    (hlog : ((Nat.log 2 X:ℝ)+2)^2 ≤ E) :
    ((admissible (sm U y) (sm V y) (sm X y) (sm X y) q).card : ℝ) ≤
    E * coeff U V X y Q D b * (4 * total (sm X y) q)^(1/2:ℝ) := by
  classical
  let I := range (Nat.log 2 X + 2) ×ˢ range (Nat.log 2 X + 2)
  let L := fun k : ℕ × ℕ => solutions (units (sm U y) q) (units (sm V y) q) (sm X y)
    (block (sm X y) q k) q.primeFactors.toList
  have hx : (sm X y).card ≤ X := (card_filter_le _ _).trans (by simp)
  have hs := (mem_filter.mp hq).2
  have hint : admissible (sm U y) (sm V y) (sm X y) (sm X y) q ⊆ I.biUnion L := by
    intro t ht
    obtain ⟨hm,he,hu,hv⟩ := mem_filter.mp ht
    simp only [mem_product] at hm
    obtain ⟨j,hj,hj'⟩ := block_cover hs hx _ hm.2.2.2
    refine mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hm.1,hu⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨hm.2.1,hv⟩,mem_product.mpr ⟨hm.2.2.1,hj'⟩⟩⟩,?_⟩⟩
    exact fun p hp => he.of_dvd (Nat.dvd_of_mem_primeFactors (mem_toList.mp hp))
  refine (Nat.cast_le.mpr ((card_le_card hint).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun k _ => block_count hQ hd hb hprod hq U V X k).trans ?_
  have ht := total_nn (sm X y) q
  rw [sum_const,nsmul_eq_mul,mul_assoc E]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold coeff box; positivity)
  simp only [I,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact (le_of_eq (by ring)).trans hlog

#print axioms modulus_count

end SmoothEnergy.Tree.Exact

/-! Count all admissible tuples without pruning light input classes. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Exact
open Finset Mix

variable {X Q y A G : ℕ} {E D b : ℝ}

noncomputable def budget (X y Q : ℕ) (E : ℝ) :=
  (((sm X y).card:ℝ)^2 + ((sm X y).card:ℝ)*((Q*y:ℕ):ℝ))*E^2

theorem concave_sum (M : Finset ℕ) (w : ℕ → ℝ) (h : ∀ q, 0 ≤ w q) :
    ∑ q ∈ M, (w q)^(1/2:ℝ) ≤ (M.card:ℝ)^(1/2:ℝ) * (∑ q ∈ M, w q)^(1/2:ℝ) := by
  have hc : (2:ℝ).HolderConjugate (2) := Real.holderConjugate_iff.mpr
    ⟨by norm_num, by norm_num⟩
  have ht := Real.inner_le_Lp_mul_Lq_of_nonneg M hc (f:=fun _ => (1:ℝ))
    (g:=fun q => (w q)^(1/2:ℝ)) (fun _ _ => zero_le_one)
    (fun i _ => Real.rpow_nonneg (h i) _)
  have hr (q) : ((w q)^(1/2:ℝ))^(2:ℝ) = w q := by
    rw [← Real.rpow_mul (h q), show (1/2:ℝ)*(2)=1 by norm_num,Real.rpow_one]
  simpa only [hr,one_mul,Real.one_rpow,sum_const,nsmul_eq_mul,mul_one] using ht

noncomputable def mainTerm (U V X y Q : ℕ) (E D b : ℝ) :=
  E * coeff U V X y Q D b *
    (((sm (Q*y) y).card:ℝ)^(1/2:ℝ) * (4 * budget X y Q E)^(1/2:ℝ))

theorem good_sum (hq : 0 < Q) (hy : 0 < y)
    (hE : 1 ≤ E) (hd : 0 < D) (hb : 0 < b) (hprod : AllProducts localFactor D b)
    (hsize : Q*y ≤ X)
    (hcard : ∀ Z : ℕ, Z ≤ X → ((sm Z y).card : ℝ) ≤ (Z:ℝ)^(1-1/2:ℝ) * E)
    (hsum : ∑ g ∈ sm X y, (g:ℝ)^(-(1-1/2:ℝ)) ≤ E)
    (hdiv : ∀ q : ℕ, 0 < q → q ≤ X → (q.divisors.card:ℝ) ≤ E)
    (hlog : ((Nat.log 2 X:ℝ)+2)^2 ≤ E) (U V : ℕ) :
    (∑ q ∈ sfmods Q y, ((admissible (sm U y) (sm V y) (sm X y) (sm X y) q).card : ℝ)) ≤
      mainTerm U V X y Q E D b := by
  have he := zero_lt_one.trans_le hE
  have hcnt : (sfmods Q y).card ≤ (sm (Q*y) y).card :=
    (card_filter_le _ _).trans (card_filter_le _ _)
  rw [show (1-1/2:ℝ) = 1/2 by norm_num] at hcard hsum
  have hw := total_sum hq hy hsize hE hcard hdiv hsum
  refine (sum_le_sum fun _ h => modulus_count hq hd hb hprod h U V X hlog).trans ?_
  rw [← mul_sum, mainTerm]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold coeff box; positivity)
  have hn (q : ℕ) := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (total_nn (sm X y) q)
  refine (concave_sum (sfmods Q y) _ hn).trans ?_
  rw [← mul_sum]
  have ht := sum_nonneg (s:=sfmods Q y) fun q _ => total_nn (sm X y) q
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hcnt) (by norm_num))
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hw (by norm_num)) (by norm_num))
    (by positivity) (by positivity)

/-- Small entries, common or square divisors, and the remaining count. -/
noncomputable def bound (X y A Q G : ℕ) (E D b : ℝ) :=
  let α : ℝ := 1-1/2
  (((sm (A*y) y).card : ℝ) + (sm (Q*G*G^2) y).card) * ((sm X y).card : ℝ)^2 +
    2 * ((X : ℝ)^α * E)^3 * (G : ℝ)^(-α) * E +
    mainTerm (A*y) (X/A) X y Q E D b

theorem energy_le_bound (hx : 0 < X) (hy : 0 < y) (ha : 0 < A) (hq : 0 < Q)
    (hg : 0 < G) (hE : 1 ≤ E) (hd : 0 < D) (hb : 0 < b)
    (hprod : AllProducts localFactor D b) (hsize : Q*y ≤ X)
    (hdiv : ∀ q : ℕ, 0 < q → q ≤ X → (q.divisors.card:ℝ) ≤ E)
    (hlog : ((Nat.log 2 X:ℝ)+2)^2 ≤ E)
    (hcard : ∀ Z : ℕ, Z ≤ X → ((sm Z y).card : ℝ) ≤ (Z:ℝ)^(1-1/2:ℝ) * E)
    (hsum : ∑ g ∈ sm X y, (g:ℝ)^(-(1-1/2:ℝ)) ≤ E) :
    energy X y ≤ bound X y A Q G E D b := by
  have hα : (0:ℝ) < 1-1/2 := by norm_num
  have h := (Nat.cast_le (α:=ℝ)).mpr (squarefree_cover (X:=X) (G:=G) ha hq hy)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_pow] at h
  apply h.trans
  exact add_le_add (add_le_add le_rfl (tail_cost hα hg hx (zero_lt_one.trans_le hE) hcard hsum))
    ((Nat.cast_le.mpr card_biUnion_le).trans (by
      rw [Nat.cast_sum]
      exact good_sum hq hy hE hd hb hprod hsize hcard hsum hdiv hlog _ _))

#print axioms energy_le_bound

end SmoothEnergy.Tree.Exact

set_option autoImplicit false
namespace SmoothEnergy.Tree.Mix
open Filter

/-- The four dyadic losses at a prime fit in any fixed positive exponent. -/
theorem polylog {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in Filter.atTop,
      2 * (100 * (2 * ((Nat.log 2 p : ℝ) + 2))^4) ≤ (p : ℝ)^ε := by
  have hr : 1 < (2 : ℝ)^ε := Real.one_lt_rpow (by norm_num) he
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4 hr).bound
      (show (0 : ℝ) < 1 / 51200 by norm_num))
  filter_upwards [eventually_ge_atTop (2 ^ (max N 2) : ℕ)] with p hp
  have hn := Nat.le_log_of_pow_le (by decide : 1 < 2) hp
  have hn₂ : (2 : ℝ) ≤ Nat.log 2 p := by exact_mod_cast (le_max_right N 2).trans hn
  have h := hN _ ((le_max_left N 2).trans hn)
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Nat.log 2 p : ℝ)^4),
    abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ)^ε)^(Nat.log 2 p))] at h
  calc
    _ ≤ 2 * (100 * (4 * (Nat.log 2 p : ℝ))^4) := by
      gcongr 2 * (100 * ?_ ^ 4)
      linarith
    _ ≤ ((2 : ℝ)^ε)^(Nat.log 2 p) := by linarith
    _ = ((2 : ℝ)^(Nat.log 2 p))^ε := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ he.le
      exact_mod_cast Nat.pow_log_le_self 2 (ne_of_gt (lt_of_lt_of_le (by positivity) hp))

end SmoothEnergy.Tree.Mix

/-! The number of divisors is eventually smaller than every positive power. -/

set_option autoImplicit false
namespace SmoothEnergy
open Finset Filter

/-- The loss at primes with p^δ < 2 is absorbed by a fixed constant.
Bernoulli's inequality controls all multiplicities at once. -/
theorem divisor_bound_const {δ : ℝ} (hd : 0 < δ) :
    ∃ D : ℝ, ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ D * (n : ℝ)^δ := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop 2))
  let C : ℝ := max 1 (1 / ((2 : ℝ)^δ - 1))
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ := zero_le_one.trans hC
  have hpiece (p a : ℕ) (hp : 2 ≤ p) :
      (a : ℝ) + 1 ≤ (if p < N then C else 1) * ((p : ℝ)^a)^δ := by
    rw [← Real.rpow_pow_comm (Nat.cast_nonneg _)]
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hpow : (2 : ℝ)^δ ≤ (p : ℝ)^δ := Real.rpow_le_rpow (by norm_num) hp' hd.le
    have h₂ := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hd
    have hb := one_add_mul_sub_le_pow (show -1 ≤ (p : ℝ)^δ by linarith) a
    by_cases h : p < N
    · rw [ite_eq_left h]
      have hc : 1 ≤ C * ((p : ℝ)^δ - 1) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub hpow le_rfl) hC₀)
        exact (div_le_iff₀ (sub_pos.mpr h₂)).mp (le_max_right _ _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hC₀)
      nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) a)]
    · rw [ite_eq_right h, one_mul]
      have hlarge : 2 ≤ (p : ℝ)^δ := hN p (le_of_not_gt h)
      exact le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) a]) hb
  refine ⟨C^N, fun n hn => ?_⟩
  have hcard : #{p ∈ n.primeFactors | p < N} ≤ N := by
    refine le_trans (card_le_card (t := range N) ?_) (card_range N).le
    exact fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then C else 1) * ((p : ℝ)^n.factorization p)^δ :=
      prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => hpiece p _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = C ^ #{p ∈ n.primeFactors | p < N} * (n : ℝ)^δ := by
      rw [prod_mul_distrib, ← prod_filter, prod_const,
        Real.finsetProd_rpow _ _ (fun _ _ => by positivity), hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcard) (by positivity)

/-- The constant at exponent ε/2 is eventually absorbed by the remaining factor. -/
theorem divisor_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n.divisors.card : ℝ) ≤ (n : ℝ)^ε := by
  obtain ⟨D,hD⟩ := divisor_bound_const (half_pos he)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop D), eventually_gt_atTop 0] with n hn hn₀
  refine (hD n hn₀.ne').trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add (by positivity), add_halves]

#print axioms divisor_bound_const
#print axioms divisor_bound
end SmoothEnergy

/-! A limiting saving of one sixteenth using the full difference weight. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Exact
open Finset Filter Topology Mix

private theorem logs {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((Nat.log 2 X:ℝ)+2)^2 ≤ (X:ℝ)^ε := by
  filter_upwards [polylog he] with X h
  have ha : ((Nat.log 2 X:ℝ)+2)^2 ≤ (2 * ((Nat.log 2 X:ℝ)+2))^4 :=
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)] :
      (1:ℝ) ≤ (Nat.log 2 X:ℝ)+2) (by decide : 2 ≤ 4)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)]) _)
  exact ha.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 200)).trans
    (by linarith only [h]))

private theorem all_divisors {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ X → (q.divisors.card:ℝ) ≤ (X:ℝ)^ε := by
  obtain ⟨D,hD⟩ := divisor_bound_const (half_pos he)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop D), eventually_gt_atTop 0] with n hn hn₀ q hq hqn
  refine (hD q hq.ne').trans ((mul_le_mul hn
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hqn) (half_pos he).le)
    (by positivity) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add (by positivity), add_halves]

theorem path {ι : Type} {l : Filter ι} {X : ι → ℕ} {K : ι → ℝ} {η : ℝ}
    (hx : Tendsto X l atTop) (hk : Tendsto K l (𝓝 2))
    (hη : 0 < η) (hη' : η < 1/16) :
    ∀ᶠ i in l, energy (X i) (cut X K i) ≤
      ((sm (X i) (cut X K i)).card : ℝ)^3 * (X i : ℝ)^(-η) := by
  have hk₁ : (1:ℝ) < 2 := one_lt_two
  obtain ⟨r,hr,hr'⟩ := exists_between hη'
  have hr₀ := hη.trans hr
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (show 8*r < 1/2 by linarith only [hr'])
  have hρ₀ : 0 < ρ := by linarith only [hr₀,hρ]
  let ε := (r-η)/10
  have he : 0 < ε := div_pos (sub_pos.mpr hr) (by norm_num)
  have hbρ : (ε+ε)*ρ < ε := by linarith only [mul_lt_mul_of_pos_left hρ' he]
  obtain ⟨D,hd,hprod⟩ := prime_product_le_slack (b:=ε) he local_nonneg
    ((polylog he).mono fun _ hi _ => hi)
  have hX := Rate.base hx
  have hA := Rate.pick hx (by norm_num : (0:ℝ) < 1/2)
  have hQ := Rate.pick hx hρ₀
  have hG := Rate.pick hx (by norm_num : (0:ℝ) < 1/8)
  have hE := hX.power ε
  have hy := Rate.heightRate hx hk hk₁
  have hU := hA.prod hy
  have hV := hX.quotient hA (by norm_num)
  have hN := hX.count hk hk₁ one_pos
  have hNU := hU.count hk hk₁ (by norm_num)
  have hNV := hV.count hk hk₁ (by norm_num)
  have hQy := hQ.prod hy
  have hM := hQy.count hk hk₁ (by linarith only [hρ₀])
  have hsmall := ((hQ.prod hG).prod (hG.natpow 2)).count hk hk₁ (by push_cast; linarith only [hρ₀])
  have h₁ := (hNU.sum hsmall).mul (hN.pow 2)
  have h₂ := (((Rate.constant hx (show (0:ℝ) < 2 by norm_num)).mul
    (((hX.power (1-1/2)).mul hE).pow 3)).mul (hG.power (-(1-1/2)))).mul hE
  have hu := ((hU.prod hy).quotient hQ (by linarith only [hρ'])).fiber hk hk₁ (by linarith only [hρ'])
  have hv := ((hV.prod hy).quotient hQ (by linarith only [hρ'])).fiber hk hk₁ (by linarith only [hρ'])
  have hw := ((hX.prod hy).quotient hQ (by linarith only [hρ'])).fiber hk hk₁ (by linarith only [hρ'])
  have hA₁ := (hNU.power (1-1/4)).mul (hu.power (1/4))
  have hA₂ := (hNV.power (1-1/4)).mul (hv.power (1/4))
  have hA₃ := (hN.power (1-1/4)).mul (hw.power (1/4))
  have hc := ((hA₁.mul hA₂).mul hA₃).mul ((Rate.constant hx hd).mul (hQy.power (ε+ε)))
  have hT := ((hN.pow 2).plus (hN.mul hQy) (by push_cast; linarith only [hρ'])).mul (hE.pow 2)
  have h₄ := (hE.mul hc).mul ((hM.power (1/2)).mul
    (((Rate.constant hx (show (0:ℝ) < 4 by norm_num)).mul hT).power (1/2)))
  have hh := (h₁.sum h₂).sum h₄
  have hcmp := hh.cmp ((hN.pow 3).mul (hX.power (-η))) (by
    rw [max_lt_iff,max_lt_iff, ← lt_sub_iff_add_lt,max_lt_iff]
    push_cast
    have heq : ε = (r-η)/10 := rfl
    repeat' apply And.intro
    all_goals linarith only [hr,hr',hρ,hρ',hbρ,heq])
  filter_upwards [hcmp,hX.natPos,hy.natPos,hA.natPos,hQ.natPos,hG.natPos,
    hQy.onNat hX (by linarith only [hρ']),card_sm_alpha_le hx hk hk₁ he,
    sum_sm_alpha_le hx hk hk₁ he, hx.eventually (logs he),hx.eventually (all_divisors he)]
    with i hi hxi hyi ha hq hg hqy hcard hsum hlog hn
  have he' := Real.one_le_rpow (show (1:ℝ) ≤ X i by exact_mod_cast hxi) he.le
  exact (energy_le_bound hxi hyi ha hq hg he' hd (add_pos he he)
    hprod hqy.le hn hlog hcard hsum).trans hi.le

#print axioms path

end SmoothEnergy.Tree.Exact

/-! Transfer a quantitative energy bound to real heights and compact intervals. -/
set_option autoImplicit false
namespace SmoothEnergy
open Filter Topology Finset

variable {ι : Type} {l : Filter ι} {X : ι → ℝ} {K : ι → ℝ} {k η : ℝ}

private theorem loglog_ratio :
    Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log (Real.log ⌊x⌋₊)) atTop (𝓝 1) := by
  have hf : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have ht : Tendsto (fun x : ℝ => Real.log (Real.log ⌊x⌋₊)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hf))
  have hh := (tendsto_const_nhds (x:=(1:ℝ))).add (ht.const_div_atTop 1)
  rw [add_zero] at hh
  have hboth : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log (Real.log x) / Real.log (Real.log ⌊x⌋₊) ∧
      Real.log (Real.log x) / Real.log (Real.log ⌊x⌋₊) ≤
        1 + 1 / Real.log (Real.log ⌊x⌋₊) := by
    filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_gt_atTop 0)] with x hx hd
    let m := (⌊x⌋₊ : ℝ)
    have hm₁ : x < m + 1 := Nat.lt_floor_add_one x
    have hm : 1 < m := by linarith
    have hx' : 1 < x := by linarith
    have hm₀ := zero_lt_one.trans hm
    have hx₀ := zero_lt_one.trans hx'
    have hsq : x ≤ m*m := by nlinarith only [hm₁, hx, sq_nonneg (m-1)]
    have hL : Real.log x ≤ Real.log m + Real.log m :=
      (Real.log_le_log hx₀ hsq).trans_eq (Real.log_mul hm₀.ne' hm₀.ne')
    have hD : Real.log (Real.log m) ≤ Real.log (Real.log x) :=
      Real.log_le_log (Real.log_pos hm) (Real.log_le_log hm₀ (Nat.floor_le hx₀.le))
    have hD' : Real.log (Real.log x) ≤ 1 + Real.log (Real.log m) := by
      have hL' : Real.log x ≤ 2 * Real.log m := by linarith only [hL]
      refine (Real.log_le_log (Real.log_pos hx') hL').trans ?_
      rw [Real.log_mul two_ne_zero (Real.log_pos hm).ne']
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 from zero_lt_two)]
    constructor
    · rw [le_div_iff₀ hd,one_mul]
      exact hD
    rw [div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne',one_mul,add_comm]
    exact hD'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2)

theorem real_path_of_nat {g : ℝ} (hx : Tendsto X l atTop) (hk : Tendsto K l (𝓝 k))
    (hη : 0 < η) (hη' : η < g)
    (hnat : ∀ {f : ι → ℕ} {J : ι → ℝ} {θ : ℝ}, Tendsto f l atTop → Tendsto J l (𝓝 k) →
      0 < θ → θ < g → ∀ᶠ i in l, energy (f i) (cut f J i) ≤
        ((sm (f i) (cut f J i)).card:ℝ)^3 * (f i:ℝ)^(-θ)) :
    ∀ᶠ i in l,
      let S := Nat.smoothNumbersUpTo ⌊X i⌋₊ (⌊Real.log (X i) ^ K i⌋₊+1)
      (Finset.addEnergy S S : ℝ) ≤ (S.card : ℝ)^3 * (X i)^(-η) := by
  obtain ⟨θ,ht,ht'⟩ := exists_between hη'
  let f (i : ι) := ⌊X i⌋₊
  let k' (i : ι) := Real.log (Real.log (X i)) / Real.log (Real.log (f i)) * K i
  have hf : Tendsto f l atTop := tendsto_nat_floor_atTop.comp hx
  have hk' : Tendsto k' l (𝓝 k) := by
    have h := (loglog_ratio.comp hx).mul hk
    rw [one_mul] at h
    exact h
  have hres := hnat hf hk' (hη.trans ht) ht'
  have hlog : Tendsto (fun i => Real.log (f i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hf)
  filter_upwards [hres,hx.eventually (eventually_gt_atTop 1),
    hlog.eventually (eventually_ge_atTop (η/(θ-η))),
    hlog.eventually (eventually_gt_atTop 1)] with i hi hxi hbig hli
  have hm : 1 < (f i : ℝ) := Real.log_pos_iff (by positivity) |>.mp (zero_lt_one.trans hli)
  have hd := Real.log_pos hli
  have heq : Real.log (f i) ^ k' i = Real.log (X i) ^ K i := by
    rw [Real.rpow_def_of_pos (Real.log_pos hm),Real.rpow_def_of_pos (Real.log_pos hxi)]
    unfold k'
    rw [← mul_assoc,mul_div_cancel₀ _ hd.ne']
  unfold energy cut at hi
  rw [heq,count_mathlib,set_mathlib] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hm),
    Real.rpow_def_of_pos (zero_lt_one.trans hxi),Real.exp_le_exp]
  have hl : Real.log (X i) ≤ 1 + Real.log (f i) := by
    have hle : X i ≤ 2 * (f i : ℝ) := by
      have hfl : X i < (f i : ℝ)+1 := Nat.lt_floor_add_one _
      linarith only [hfl,hm]
    refine (Real.log_le_log (zero_lt_one.trans hxi) hle).trans ?_
    rw [Real.log_mul two_ne_zero (zero_lt_one.trans hm).ne']
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
  have hr := (div_le_iff₀ (sub_pos.mpr ht)).mp hbig
  linarith only [hr,mul_le_mul_of_nonneg_right hl hη.le]

end SmoothEnergy

/-! Count exact lifts separately over each pair of residue classes. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset

def congruent (U V B C : Finset ℕ) (q : ℕ) :=
  (U ×ˢ V ×ˢ B ×ˢ C).filter fun t => t.1*t.2.1+t.2.2.1 ≡ t.2.2.2 [MOD q]

def slice (U V B C Z : Finset ℕ) (q : ℕ) :=
  (congruent U V B C q).filter fun t => ∃ z ∈ Z, t.1*t.2.1+t.2.2.1 = t.2.2.2+q*z

private def key (q : ℕ) (t : ℕ × ℕ × ℕ × ℕ) :=
  (t.1,t.2.1,t.2.2.1%q,t.2.2.2%q)

/-- With the two factors fixed, one congruent pair certifies the whole rectangle. -/
private theorem full_class {U V B C : Finset ℕ} {q u v b c : ℕ}
    (ht : (u,v,b,c) ∈ congruent U V B C q) :
    (fiber B q (b%q)).card * (fiber C q (c%q)).card ≤
      #{t ∈ congruent U V B C q | key q t = (u,v,b%q,c%q)} := by
  simp only [congruent,mem_filter,mem_product] at ht
  obtain ⟨⟨hu,hv,_,_⟩,he⟩ := ht
  rw [← card_product]
  refine card_le_card_of_injOn (fun x => (u,v,x)) ?_ ?_
  · rintro ⟨x,y⟩ hxy
    simp only [mem_coe,mem_product,fiber,mem_filter] at hxy
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := hxy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,mem_product.mpr ⟨hx,hy⟩⟩⟩
    · change (u*v+x)%q = y%q
      rw [Nat.add_mod,hx',← Nat.add_mod,hy']
      exact he
    · simp only [key,hx',hy']
  · exact fun _ _ _ _ h => congrArg (fun t => t.2.2) h

/-- A relative estimate in every rectangle also holds for their union. -/
theorem slice_le (U V B C Z : Finset ℕ) (q : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ (u v i j : ℕ) (T : Finset (ℕ × ℕ)), T ⊆ fiber B q i ×ˢ fiber C q j →
      (∀ t ∈ T, ∃ z ∈ Z, u*v+t.1=t.2+q*z) →
      (T.card:ℝ) ≤ L * (((fiber B q i).card:ℝ) * (fiber C q j).card)) :
    ((slice U V B C Z q).card:ℝ) ≤ L * (congruent U V B C q).card := by
  let R := (congruent U V B C q).image (key q)
  have hc : ∀ t ∈ congruent U V B C q, key q t ∈ R :=
    fun _ ht => mem_image_of_mem _ ht
  have hs : ∀ t ∈ slice U V B C Z q, key q t ∈ R :=
    fun t ht => hc t (mem_filter.mp ht).1
  rw [card_eq_sum_card_fiberwise hs,card_eq_sum_card_fiberwise hc,
    Nat.cast_sum,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨⟨u,v,b,c⟩,ht,rfl⟩ := mem_image.mp hr
  let T := (fiber B q (b%q) ×ˢ fiber C q (c%q)).filter
    fun t => ∃ z ∈ Z, u*v+t.1 = t.2+q*z
  have hT := h u v (b%q) (c%q) T (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2)
  refine le_trans (Nat.cast_le.mpr ?_) (hT.trans (mul_le_mul_of_nonneg_left ?_ hL))
  · refine card_le_card_of_injOn (fun t => t.2.2) ?_ ?_
    · rintro ⟨a,d,x,y⟩ hm
      simp only [mem_coe,mem_filter,mem_product,slice,congruent,key,Prod.mk.injEq] at hm
      obtain ⟨⟨⟨⟨_,_,hx,hy⟩,_⟩,hz⟩,rfl,rfl,hx',hy'⟩ := hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx,hx'⟩,
        mem_filter.mpr ⟨hy,hy'⟩⟩,hz⟩
    · rintro ⟨a,d,x,y⟩ hm ⟨a',d',x',y'⟩ hm' he
      have hk := (mem_filter.mp hm).2.trans (mem_filter.mp hm').2.symm
      simp only [key,Prod.mk.injEq] at he hk ⊢
      exact ⟨hk.1,hk.2.1,he⟩
  · rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (full_class ht)

/-- The block tests only use residues modulo divisors of q. -/
private theorem same_block {S : Finset ℕ} {q x y : ℕ} {ij : ℕ × ℕ}
    (hx : x ∈ Exact.block S q ij) (hy : y ∈ S) (he : y ≡ x [MOD q]) :
    y ∈ Exact.block S q ij := by
  obtain ⟨hg,hf,l,hl,hw⟩ := mem_filter.mp hx
  have hq : y%q = x%q := he
  have hd (m : ℕ) (hm : m ∣ q) : y%m = x%m := he.of_dvd hm
  refine mem_filter.mpr ⟨mem_Good.mpr ⟨hy,?_⟩,?_,l,hl,?_⟩
  · intro m hm
    unfold heavy
    rw [hd m hm]
    exact (mem_Good.mp hg).2 m hm
  · rw [hq]
    exact hf
  · unfold Exact.weight
    rw [hq,hd l (Nat.mem_divisors.mp hl).1]
    exact hw

/-- The dyadic lower bound persists inside each occupied block fibre. -/
theorem block_lower (S : Finset ℕ) {q : ℕ} (hq : Squarefree q) (ij : ℕ × ℕ) (i : ℕ)
    (h : (fiber (Exact.block S q ij) q i).Nonempty) :
    (2:ℝ)^ij.2 ≤ 2 * ((fiber (Exact.block S q ij) q i).card:ℝ) := by
  obtain ⟨x,hxi⟩ := h
  obtain ⟨hx,rfl⟩ := mem_filter.mp hxi
  obtain ⟨hg,_,l,hl,hw⟩ := mem_filter.mp hx
  have hs := (Exact.block_data S hq ij).1 hx
  have hF : 0 < ((fiber S l (x%l)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨hs,rfl⟩⟩)
  have hd : (S.card:ℝ)*(l:ℝ)^(-(1/2:ℝ))/(fiber S l (x%l)).card ≤ (2:ℝ)^ij.1 := by
    have hm := (mem_Good.mp hg).2 l (Nat.mem_divisors.mp hl).1
    unfold heavy at hm
    rw [show (1-1/2:ℝ) = 1/2 by norm_num, div_le_iff₀ (by positivity)] at hm
    rw [div_le_iff₀ hF,mul_comm ((2:ℝ)^ij.1)]
    exact hm
  have hi : fiber S q (x%q) ⊆ fiber (Exact.block S q ij) q (x%q) := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨same_block hx hy he,he⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^ij.1)
  refine hw.trans ?_
  unfold Exact.weight
  rw [mul_left_comm ((2:ℝ)^ij.1),mul_comm ((2:ℝ)^ij.1)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.mpr (card_le_card hi)) hd (by positivity) (by positivity)) zero_le_two

#print axioms slice_le
#print axioms block_lower
end SmoothEnergy.Tree.Rise

/-! Count the lifts of a residue incidence by the additive energy of the quotient set. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset

private theorem same_value {α β : Type*} [DecidableEq β] (S : Finset α) (U : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ U) :
    S.card^2 ≤ U.card * #{x ∈ S ×ˢ S | f x.1 = f x.2} := by
  have h : #{x ∈ S ×ˢ S | f x.1 = f x.2} = ∑ y ∈ U, #{x ∈ S | f x = y}^2 := by
    rw [card_eq_sum_card_fiberwise (f := fun x => f x.1) (t := U)
      (fun _ hx => hf _ (mem_product.mp (mem_filter.mp hx).1).1)]
    refine sum_congr rfl fun y _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext x
    simp only [mem_product, mem_filter]
    grind
  rw [h, card_eq_sum_card_fiberwise hf]
  simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℕ)) (fun y => #{x ∈ S | f x = y})

private def collisionSet (B Z : Finset ℕ) (q : ℕ) :=
  ((B ×ˢ B) ×ˢ Z ×ˢ Z).filter fun x => x.1.1 + q*x.2.2 = x.1.2 + q*x.2.1

private theorem matches_sq (B Z : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    (collisionSet B Z q).card^2 ≤ B.card^3 * addEnergy Z Z := by
  refine (same_value (collisionSet B Z q) (B ×ˢ B) Prod.fst
    (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1)).trans ?_
  rw [card_product, pow_succ, sq, mul_assoc (B.card * B.card)]
  apply Nat.mul_le_mul_left
  unfold addEnergy
  rw [← card_product B]
  refine card_le_card_of_injOn
    (fun x => (x.1.1.1, (x.1.2.1,x.1.2.2), x.2.2.2,x.2.2.1)) ?_ ?_
  · rintro ⟨⟨⟨b,b'⟩,z,z'⟩,⟨c,c'⟩,w,w'⟩ hx
    simp only [mem_coe, collisionSet, mem_filter, mem_product, Prod.mk.injEq] at hx ⊢
    obtain ⟨⟨⟨⟨⟨hb,_⟩,hz,hz'⟩,he⟩,⟨⟨_,hw,hw'⟩,he'⟩⟩,rfl,rfl⟩ := hx
    refine ⟨hb,⟨⟨hz,hz'⟩,hw',hw⟩,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [mul_add, mul_add]
    omega
  · rintro ⟨⟨⟨b,b'⟩,z,z'⟩,⟨c,c'⟩,w,w'⟩ hx ⟨⟨⟨d,d'⟩,u,u'⟩,⟨e,e'⟩,v,v'⟩ hy h
    simp only [mem_coe, collisionSet, mem_filter, mem_product, Prod.mk.injEq] at hx hy h ⊢
    obtain ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩ := h
    omega

/-- In a fixed congruence class, retaining the smooth quotient costs its fourth moment. -/
theorem lift_young {B C Z : Finset ℕ} {a q : ℕ} {T : Finset (ℕ × ℕ)}
    (hq : 0 < q) (hT : T ⊆ B ×ˢ C)
    (hz : ∀ t ∈ T, ∃ z ∈ Z, a + t.1 = t.2 + q*z) :
    T.card^4 ≤ addEnergy Z Z * (B.card * C.card)^2 * B.card := by
  choose! z hm he using hz
  have h : T.card^2 ≤ C.card * (collisionSet B Z q).card := by
    refine (same_value T C Prod.snd (fun _ ht => (mem_product.mp (hT ht)).2)).trans ?_
    apply Nat.mul_le_mul_left
    refine card_le_card_of_injOn (fun x => ((x.1.1,x.2.1),z x.1,z x.2)) ?_ ?_
    · intro x hx
      obtain ⟨hxy,hc⟩ := mem_filter.mp hx
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp (hT hx)).1,
        (mem_product.mp (hT hy)).1⟩,mem_product.mpr ⟨hm _ hx,hm _ hy⟩⟩,?_⟩
      dsimp
      have h₁ := he _ hx
      have h₂ := he _ hy
      omega
    · intro x hx y hy hxy
      obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).1
      obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp hy).1
      simp only [Prod.mk.injEq] at hxy
      have h₁ := he _ hx₁
      have h₂ := he _ hx₂
      rw [hxy.1.1,hxy.2.1] at h₁
      rw [hxy.1.2,hxy.2.2] at h₂
      exact Prod.ext (Prod.ext hxy.1.1 (add_right_cancel (h₁.symm.trans (he _ hy₁))))
        (Prod.ext hxy.1.2 (add_right_cancel (h₂.symm.trans (he _ hy₂))))
  calc
    T.card^4 = (T.card^2)^2 := by ring
    _ ≤ (C.card * (collisionSet B Z q).card)^2 := Nat.pow_le_pow_left h 2
    _ ≤ C.card^2 * (B.card^3 * addEnergy Z Z) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (matches_sq B Z hq)
    _ = _ := by ring

#print axioms lift_young
end SmoothEnergy.Tree.Rise

/-! Iterating an asymmetric prime estimate without independent residue coordinates. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset Exact
open Mix (Avoid Input mul4 localFactor input)

variable {H A B C D : Finset ℕ} {p : ℕ} {ps : List ℕ} {F a b c d L : ℝ}

private theorem three {t : ℝ} (h : 0 ≤ F) :
    (∑ i ∈ residues H p, (child t (1/4) F H p ps i)^(4/3:ℝ))^(3/4:ℝ) ≤
      norm t (1/4) F H (p::ps) := by
  have hu := child_power (H:=H) (p:=p) (ps:=ps) (e:=1/4) (t:=t) (by norm_num) (by norm_num) h
  rw [show (1:ℝ)-1/4=3/4 by norm_num,show ((3/4:ℝ)⁻¹)=4/3 by norm_num] at hu
  exact hu

private theorem two (h : 0 ≤ F) :
    (∑ i ∈ residues H p, (child (2/3) (1/2) F H p ps i)^2)^(1/2:ℝ) ≤
      norm (2/3) (1/2) F H (p::ps) := by
  have hu := child_power (H:=H) (p:=p) (ps:=ps) (e:=1/2) (t:=2/3) (by norm_num) (by norm_num) h
  rw [show (1:ℝ)-1/2=1/2 by norm_num,show ((1/2:ℝ)⁻¹)=2 by norm_num] at hu
  simpa only [Real.rpow_two] using hu

private theorem inside (H : Finset ℕ) (hp : 0 < p) : residues H p ⊆ range p := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hp)

private theorem balance (hp : 0 < p) :
    scale 1 p^(1/4:ℝ)*a * (scale 1 p^(1/4:ℝ)*b) * (scale (2/3) p^(1/4:ℝ)*c) *
      (scale (2/3) p^(1/2:ℝ)*d) / (p:ℝ) = a*b*c*d := by
  have he : (scale 1 p^(1/4:ℝ))^2 *
      (scale (2/3) p^(1/4:ℝ) * scale (2/3) p^(1/2:ℝ)) = p := by
    rw [← Real.rpow_mul_natCast (scale_pos 1 p).le,scale_eq hp zero_le_one,Real.rpow_one,
      ← Real.rpow_add (scale_pos _ p),scale_eq hp (by norm_num : (0:ℝ) ≤ 2/3),
      ← Real.rpow_mul (by positivity),← Real.rpow_add (by positivity)]
    norm_num
  rw [div_eq_iff (Nat.cast_pos.mpr hp).ne']
  conv_rhs => rw [← he]
  ring

private theorem head (hp : 0 < p) (hL : 0 ≤ L) (hin : Input p L)
    (hu : 0 ∉ residues A p) (hv : 0 ∉ residues B p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∑ i ∈ residues A p, ∑ j ∈ residues B p, ∑ k ∈ residues C p, ∑ l ∈ residues D p,
      child 1 (1/4) a A p ps i * child 1 (1/4) b B p ps j *
        child (2/3) (1/4) c C p ps k * child (2/3) (1/2) d D p ps l * line p i j k l ≤
    norm 1 (1/4) a A (p::ps) * norm 1 (1/4) b B (p::ps) * norm (2/3) (1/4) c C (p::ps) *
      norm (2/3) (1/2) d D (p::ps) * (2*L) := by
  refine (hin _ _ _ _ (inside _ hp) (inside _ hp) (inside _ hp) (inside _ hp) hu hv
    (child 1 (1/4) a A p ps) (child 1 (1/4) b B p ps) (child (2/3) (1/4) c C p ps) (child (2/3) (1/2) d D p ps)
    (fun i _ => child_nonneg ha i) (fun i _ => child_nonneg hb i)
    (fun i _ => child_nonneg hc i) (fun i _ => child_nonneg hd i)).trans ?_
  rw [mul_comm _ (2*L),mul_comm 2,mul_assoc L 2, two_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL
  · refine mul4 (three ha) (three hb) (three hc) (two hd) ?_ ?_ ?_ ?_
    all_goals apply Real.rpow_nonneg; apply sum_nonneg; intro i _
    · exact Real.rpow_nonneg (child_nonneg ha i) _
    · exact Real.rpow_nonneg (child_nonneg hb i) _
    · exact Real.rpow_nonneg (child_nonneg hc i) _
    · positivity
  · refine le_trans ?_ (balance hp).le
    refine div_le_div_of_nonneg_right (mul4
      (child_total (by norm_num) (by norm_num) ha)
      (child_total (by norm_num) (by norm_num) hb)
      (child_total (by norm_num) (by norm_num) hc)
      (child_total (by norm_num) (by norm_num) hd)
      (sum_nonneg fun i _ => child_nonneg ha i) (sum_nonneg fun i _ => child_nonneg hb i)
      (sum_nonneg fun i _ => child_nonneg hc i) (sum_nonneg fun i _ => child_nonneg hd i))
        (by positivity)

/-- Rectangular estimates multiply over the prime coordinates. -/
theorem tensor (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : ∀ p ∈ ps, p.Prime) (hu : Avoid A ps) (hv : Avoid B ps)
    (hA : Bounded A ps a) (hB : Bounded B ps b) (hC : Bounded C ps c)
    (hD : Bounded D ps d) :
    ((solutions A B C D ps).card : ℝ) ≤
      norm 1 (1/4) a A ps * norm 1 (1/4) b B ps * norm (2/3) (1/4) c C ps *
      norm (2/3) (1/2) d D ps * (ps.map localFactor).prod := by
  induction ps generalizing A B C D with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one]
    apply (Nat.cast_le.mpr (card_filter_le _ _)).trans
    simp only [card_product,Nat.cast_mul,← mul_assoc]
    exact mul4 (nil_le (by norm_num) (by norm_num) ha hA)
      (nil_le (by norm_num) (by norm_num) hb hB)
      (nil_le (by norm_num) (by norm_num) hc hC)
      (nil_le (by norm_num) (by norm_num) hd hD)
      (by positivity) (by positivity) (by positivity) (by positivity)
  | cons p ps ih =>
    have hp := hs p List.mem_cons_self
    have hw := head (C:=C) (D:=D) (ps:=ps) hp.pos (by unfold mixLoss; positivity : 0 ≤ mixLoss p) (input hp)
      (hu p List.mem_cons_self) (hv p List.mem_cons_self) ha hb hc hd
    rw [List.map_cons,List.prod_cons,← mul_assoc _ (localFactor p)]
    refine (step_count A B C D p ps).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hw (Mix.prod_nonneg _)))
    simp only [sum_mul]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
      sum_le_sum fun l _ => ?_
    rw [mul_right_comm _ (line p i j k l)]
    exact mul_le_mul_of_nonneg_right
      (ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
        (hu.child i) (hv.child j) (hA.child i) (hB.child j) (hC.child k) (hD.child l))
      (by unfold line; split <;> norm_num)

#print axioms tensor

end SmoothEnergy.Tree.Rise

/-! Charge two thirds of each additive projection to differences. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset Exact

private theorem scale_prod (t : ℝ) (s : List ℕ) :
    (s.prod : ℝ)^t ≤ (s.map (scale t)).prod := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [List.prod_cons, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      List.map_cons, List.prod_cons]
    exact mul_le_mul (le_max_right _ _) ih (by positivity) (scale_pos t p).le

theorem cap {H G : Finset ℕ} {q : ℕ} {J : ℝ} (hJ : 0 < J)
    (hq : Squarefree q) (hg : G ⊆ Good (1-1/2) H q J) :
    capacity (scale (2/3)) G q.primeFactors.toList ≤
      2^q.primeFactors.toList.length * J^(2/3:ℝ) := by
  apply capacity_le (scale_pos (2/3))
  intro s hs
  have hd : s.prod ∣ q := hs.prod_dvd_prod.trans (primeFactors_list_prod hq).dvd
  have hl := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq.ne_zero)
  have hl' : 0 < (s.prod:ℝ) := Nat.cast_pos.mpr hl
  have h₁ := (Nat.cast_le (α:=ℝ)).mpr (residues_card_le G hl)
  have h₂ : ((residues G s.prod).card : ℝ) ≤ J * (s.prod:ℝ)^(1-1/2:ℝ) := (Nat.cast_le.mpr (card_le_card (image_subset_image hg))).trans
    (good_residues_le (α:=1-1/2) H hJ hl hd)
  have ht : 0 ≤ (2/3:ℝ) := by norm_num
  have hu : 0 ≤ (1/3:ℝ) := by norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scale_prod _ s) (by positivity))
  have hi := mul_le_mul (Real.rpow_le_rpow (by positivity) h₁ hu)
    (Real.rpow_le_rpow (by positivity) h₂ ht) (by positivity) (by positivity)
  rw [← Real.rpow_add_of_nonneg (by positivity) hu ht,show (1/3:ℝ)+2/3=1 by norm_num,
    Real.rpow_one, Real.mul_rpow hJ.le (by positivity), ← Real.rpow_mul hl'.le,
    mul_left_comm, ← Real.rpow_add hl',show (1/3:ℝ)+(1-1/2)*(2/3)=2/3 by norm_num] at hi
  exact hi

theorem norm_le {J F e : ℝ} {q : ℕ} {H G : Finset ℕ}
    (he : 0 < e) (he' : e ≤ 1/2) (hj : 0 < J) (hf : 0 < F) (hq : Squarefree q)
    (hg : G ⊆ H) (hc : G ⊆ Good (1-1/2) H q J)
    (hw : (G.card:ℝ) * (F * J) ≤ 4 * total H q) :
    norm (2/3) e F G q.primeFactors.toList ≤ 2^q.primeFactors.toList.length *
      ((H.card:ℝ)^(1-e-2/3*e) * (4 * total H q)^(2/3*e) * F^(e/3)) := by
  let A : ℝ := 2^q.primeFactors.toList.length
  have hA : 1 ≤ A := one_le_pow₀ one_le_two
  have hA' := zero_le_one.trans hA
  have ht := total_nn H q
  have hu : 0 ≤ 1-e-2/3*e := by linarith
  have hv : 0 ≤ 2/3*e := by positivity
  have hF := mul_nonneg hf.le (capacity_nonneg (H:=G) (ps:=q.primeFactors.toList) (scale_pos (2/3)))
  have heA := (Real.rpow_le_rpow_of_exponent_le hA (show e ≤ 1 by linarith)).trans_eq
    (Real.rpow_one A)
  have hG := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hg)) hu
  have hW := Real.rpow_le_rpow (by positivity) hw hv
  have h := mul_le_mul heA (mul_le_mul_of_nonneg_right
    (mul_le_mul hG hW (by positivity) (by positivity)) (by positivity : 0 ≤ F^(e/3)))
    (by positivity) hA'
  unfold Exact.norm
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hF
    (mul_le_mul_of_nonneg_left (cap hj hq hc) hf.le) he.le) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) h
  change (G.card:ℝ)^(1-e) * (F * (A * J^(2/3:ℝ)))^e = _
  rw [Real.mul_rpow hf.le (by positivity), Real.mul_rpow hA' (by positivity),
    ← Real.rpow_mul hj.le,Real.mul_rpow (Nat.cast_nonneg _) (show 0 ≤ F * J by positivity),
    Real.mul_rpow hf.le hj.le,← mul_assoc _ ((G.card:ℝ)^(2/3*e)),
    ← Real.rpow_add_of_nonneg (Nat.cast_nonneg G.card) hu hv, sub_add_cancel]
  rw [show F^e = F^(2/3*e) * F^(e/3) by
    rw [← Real.rpow_add hf, show (2/3:ℝ)*e+e/3=e by ring]]
  ring

end SmoothEnergy.Tree.Rise

/-! Enforce smoothness of the fourth quotient within each pair of residue classes. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset Exact

noncomputable def cost (F G : ℝ) (Z : Finset ℕ) :=
  (64 * (addEnergy Z Z:ℝ))^(1/12:ℝ) / (F^(1/12:ℝ) * G^(1/6:ℝ))

private theorem interpolate {b c m F G H : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hm : 0 ≤ m) (hf : 0 < F) (hg : 0 < G) (hh : 0 ≤ H)
    (hB : F ≤ 4*b) (hC : G ≤ 4*c) (ht : m ≤ b*c)
    (hy : m^4 ≤ H * (b*c)^2 * b) :
    m ≤ (64*H)^(1/12:ℝ) / (F^(1/12:ℝ)*G^(1/6:ℝ)) * (b*c) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) (by positivity)
  simp only [mul_pow, ← Real.rpow_mul_natCast hf.le, ← Real.rpow_mul_natCast hg.le,
    ← Real.rpow_mul_natCast (show 0 ≤ 64*H by positivity)]
  rw [show (1/12:ℝ)*((12:ℕ):ℝ)=1 by norm_num,
    show (1/6:ℝ)*((12:ℕ):ℝ)=2 by norm_num,Real.rpow_one,Real.rpow_one,Real.rpow_two]
  have h := mul_le_mul (mul_le_mul hy (pow_le_pow_left₀ hm ht 8) (by positivity) (by positivity))
    (mul_le_mul hB (pow_le_pow_left₀ hg.le hC 2) (by positivity) (by positivity))
    (by positivity) (by positivity)
  convert h using 1 <;> ring

noncomputable def width (i : ℕ × ℕ) : ℝ := 2 * (2:ℝ)^i.2

theorem width_pos (i : ℕ × ℕ) : 0 < width i := by unfold width; positivity

theorem cost_nn (i j : ℕ × ℕ) (Z : Finset ℕ) : 0 ≤ cost (width i) (width j) Z := by
  unfold cost width
  positivity

theorem slice_bound {q : ℕ} (hq : Squarefree q) (U V S Z : Finset ℕ) (i j : ℕ × ℕ) :
    ((slice U V (block S q i) (block S q j) Z q).card:ℝ) ≤
      cost (width i) (width j) Z * (solutions U V (block S q i) (block S q j)
        q.primeFactors.toList).card := by
  refine (slice_le _ _ _ _ _ _ _ (cost_nn i j Z) ?_).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (cost_nn i j Z))
  rotate_left
  · intro t ht
    obtain ⟨hm,he⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hm,fun p hp => he.of_dvd (Nat.dvd_of_mem_primeFactors (mem_toList.mp hp))⟩
  intro u v k l T ht hz
  rcases T.eq_empty_or_nonempty with h|⟨t,h⟩
  · rw [h,card_empty,Nat.cast_zero]
    exact mul_nonneg (cost_nn _ _ _) (by positivity)
  obtain ⟨h₁,h₂⟩ := mem_product.mp (ht h)
  have hu := block_lower S hq i k ⟨_,h₁⟩
  have hv := block_lower S hq j l ⟨_,h₂⟩
  have he := lift_young (Nat.pos_of_ne_zero hq.ne_zero) ht hz
  have hb := card_le_card ht
  rw [card_product] at hb
  exact interpolate (by positivity) (by positivity) (by positivity) (width_pos i) (width_pos j)
    (by positivity) (by unfold width; linarith only [hu]) (by unfold width; linarith only [hv])
    (by exact_mod_cast hb) (by exact_mod_cast he)

#print axioms slice_bound

end SmoothEnergy.Tree.Rise

/-! Keep the short fourth coordinate and estimate its contribution by energy. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset

def small (S D : Finset ℕ) := (quadruples S).filter fun t => t.2.2.2 ∈ D

def lifted (U V S Z : Finset ℕ) (q : ℕ) :=
  (admissible U V S S q).filter fun t =>
    ∃ z ∈ Z, t.1*t.2.1+t.2.2.1=t.2.2.2+q*z

/-- Cauchy–Schwarz on a common value. This will be used with both sums
and signed differences. -/
private theorem common_sq {α β : Type} [DecidableEq β] (P Q : Finset α) (f g : α → β) :
    #{t ∈ P ×ˢ Q | f t.1 = g t.2}^2 ≤
      #{t ∈ P ×ˢ P | f t.1 = f t.2} * #{t ∈ Q ×ˢ Q | g t.1 = g t.2} := by
  classical
  let R := P.image f ∪ Q.image g
  have hp : ∀ x ∈ P, f x ∈ R := fun _ h => mem_union.mpr (Or.inl (mem_image_of_mem _ h))
  have hq : ∀ x ∈ Q, g x ∈ R := fun _ h => mem_union.mpr (Or.inr (mem_image_of_mem _ h))
  have hf (A B : Finset α) (u v : α → β) (hA : ∀ x ∈ A, u x ∈ R) :
      #{t ∈ A ×ˢ B | u t.1 = v t.2} =
      ∑ z ∈ R, #{x ∈ A | u x = z} * #{y ∈ B | v y = z} := by
    rw [card_filter, sum_product, ← sum_fiberwise_of_maps_to hA]
    refine sum_congr rfl fun z _ => ?_
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    simp only [(mem_filter.mp hx).2,card_filter]
    exact sum_congr rfl fun _ _ => if_congr eq_comm rfl rfl
  rw [hf P Q f g hp, hf P P f f hp, hf Q Q g g hq]
  simp only [← sq]
  apply sum_mul_sq_le_sq_mul_sq

private theorem mixed_sq (S D : Finset ℕ) :
    (addEnergy S D)^2 ≤ addEnergy S S * addEnergy D D := by
  let f := fun x : ℕ × ℕ => (x.1 : ℤ) - x.2
  let g := fun x : ℕ × ℕ => (x.2 : ℤ) - x.1
  have hself (A : Finset ℕ) :
      #{t ∈ (A ×ˢ A) ×ˢ A ×ˢ A | f t.1 = f t.2} = addEnergy A A := by
    unfold addEnergy
    refine card_bij (fun t _ => (t.1,t.2.2,t.2.1)) ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,c,d⟩ ht
      simp only [mem_filter,mem_product,f] at ht ⊢
      exact ⟨⟨ht.1.1,ht.1.2.2,ht.1.2.1⟩, by omega⟩
    · rintro ⟨⟨a,b⟩,c,d⟩ _ ⟨⟨e,f⟩,g,h⟩ _ ht
      simp only [Prod.mk.injEq] at ht ⊢
      tauto
    · rintro ⟨⟨a,b⟩,c,d⟩ ht
      refine ⟨((a,b),d,c),?_,rfl⟩
      simp only [mem_filter,mem_product,f] at ht ⊢
      exact ⟨⟨ht.1.1,ht.1.2.2,ht.1.2.1⟩, by omega⟩
  have hg (x y : ℕ × ℕ) : (g x = g y) = (f x = f y) := by
    unfold f g
    apply propext
    omega
  have hc := common_sq (S ×ˢ S) (D ×ˢ D) f g
  simp only [hg, hself] at hc
  refine le_trans (le_of_eq ?_) hc
  unfold addEnergy
  congr 2
  ext t
  simp only [mem_filter,f,g]
  exact and_congr_right fun _ => by omega

private theorem cube (D : Finset ℕ) : addEnergy D D ≤ D.card^3 := by
  rw [← count_mathlib]
  calc
    _ ≤ #(D ×ˢ D ×ˢ D) := by
      refine card_le_card_of_injOn (fun t => (t.1,t.2.1,t.2.2.1)) ?_ ?_
      · intro t ht
        simp only [mem_coe, quadruples, mem_filter, mem_product] at ht
        exact mem_product.mpr ⟨ht.1.1,mem_product.mpr ⟨ht.1.2.1,ht.1.2.2.1⟩⟩
      · rintro ⟨a,b,c,d⟩ ht ⟨e,f,g,h⟩ hu he
        simp only [mem_coe, quadruples, mem_filter, Prod.mk.injEq] at ht hu he ⊢
        obtain ⟨rfl,rfl,rfl⟩ := he
        exact ⟨rfl,rfl,rfl,add_left_cancel (ht.2.symm.trans hu.2)⟩
    _ = _ := by rw [card_product,card_product]; ring

theorem short_count (S D : Finset ℕ) :
    ((small S D).card:ℝ) ≤ (Finset.addEnergy S S : ℝ)^(3/4:ℝ) * (D.card:ℝ)^(3/4:ℝ) := by
  let f := fun x : ℕ × ℕ => x.1 + x.2
  have ht : (small S D).card ≤ #{t ∈ (S ×ˢ S) ×ˢ (S ×ˢ D) | f t.1 = f t.2} := by
    refine card_le_card_of_injOn (fun t => ((t.1,t.2.1),t.2.2)) ?_ ?_
    · intro t h
      simp only [mem_coe, small, quadruples, mem_filter, mem_product, f] at h ⊢
      tauto
    · rintro ⟨a,b,c,d⟩ _ ⟨e,f,g,h⟩ _ he
      simpa only [Prod.mk.injEq, and_assoc] using he
  have hs : (small S D).card^2 ≤ addEnergy S S * addEnergy S D := by
    rw [addEnergy_eq_card_filter,addEnergy_eq_card_filter]
    exact (Nat.pow_le_pow_left ht 2).trans (common_sq (S ×ˢ S) (S ×ˢ D) f f)
  have h4 : (small S D).card^4 ≤ (addEnergy S S)^3 * D.card^3 := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul]
    calc
      _ ≤ (addEnergy S S * addEnergy S D)^2 := Nat.pow_le_pow_left hs 2
      _ ≤ (addEnergy S S)^2 * (addEnergy S S * D.card^3) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ ((mixed_sq S D).trans (Nat.mul_le_mul_left _ (cube D)))
      _ = _ := by ring
  refine le_of_sq_le_sq (le_of_sq_le_sq ?_ (by positivity)) (by positivity)
  rw [← pow_mul, ← pow_mul, mul_pow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast (by positivity),
    show (3/4:ℝ)*((↑(2*2:ℕ)):ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast h4

/-- Charge the fourth-coordinate exception directly, and use the original
divisor count with a zero cutoff for all remaining exceptions. -/
private theorem count_short {X y A D G : ℕ} {T : Finset (ℕ × ℕ × ℕ × ℕ)}
    (hT : T ⊆ quadruples (sm X y))
    (hbad : ∀ t ∈ T, t.1 ≤ A ∨ t.2.2.2 ≤ D ∨ G < t.1.gcd t.2.2.2 ∨
      ∃ g : ℕ, G < g ∧ g^2 ∣ t.2.2.2) :
    T.card ≤ (sm A y).card * (sm X y).card^2 + (small (sm X y) (sm D y)).card +
      ∑ g ∈ (sm X y).filter (G < ·),
        ((sm (X/g) y).card^2 * (sm X y).card + (sm (X/g^2) y).card * (sm X y).card^2) := by
  let C := small (sm X y) (sm D y)
  have hs : T \ C ⊆ quadruples (sm X y) := sdiff_subset.trans hT
  have hb := count_exceptional (D:=0) (A:=A) (G:=G) hs (by
    intro t ht
    obtain ⟨hm, hn⟩ := mem_sdiff.mp ht
    have hd : ¬ t.2.2.2 ≤ D := by
      intro hle
      have ha := hT hm
      have h := ha
      simp only [quadruples,mem_filter,mem_product] at h
      exact hn (mem_filter.mpr ⟨ha,mem_sm_of_dvd h.1.2.2.2 (dvd_refl _) hle⟩)
    rcases hbad t hm with h | h | h
    · exact Or.inl h
    · exact (hd h).elim
    exact Or.inr (Or.inr h))
  have h0 : sm 0 y = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (Nat.not_le_of_gt (mem_sm.mp hx).1.1) (mem_sm.mp hx).1.2
  rw [h0,card_empty,add_zero] at hb
  have hi := (card_le_card (show T ⊆ (T \ C) ∪ C by
    intro t ht
    by_cases hc : t ∈ C
    · exact mem_union.mpr (Or.inr hc)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ht,hc⟩)))).trans (card_union_le _ _)
  rw [add_right_comm]
  exact hi.trans (Nat.add_le_add_right hb _)

/-- Each nonexceptional quadruple gives at least one admissible tuple.
An admissible tuple determines the original quadruple without remembering q. -/
theorem lift_cover {X y A Q G : ℕ} (hA : 0 < A) (hQ : 0 < Q) (hy : 0 < y) :
    (quadruples (sm X y)).card ≤
      (sm (A*y) y).card * (sm X y).card^2 + (small (sm X y) (sm (Q*G*G^2) y)).card +
      (∑ g ∈ (sm X y).filter (G < ·),
        ((sm (X/g) y).card^2 * (sm X y).card + (sm (X/g^2) y).card * (sm X y).card^2)) +
      ((sfmods Q y).biUnion (lifted (sm (A*y) y) (sm (X/A) y) (sm X y) (sm (X/Q) y))).card := by
  classical
  let S := sm X y
  let W := (sfmods Q y).biUnion (lifted (sm (A*y) y) (sm (X/A) y) S (sm (X/Q) y))
  let recover := fun t : ℕ × ℕ × ℕ × ℕ =>
    (t.1*t.2.1,t.2.2.1,t.2.2.2,t.1*t.2.1+t.2.2.1-t.2.2.2)
  let T := quadruples S \ W.image recover
  have hc : quadruples S ⊆ T ∪ W.image recover := by
    intro t ht
    by_cases hi : t ∈ W.image recover
    · exact mem_union.mpr (Or.inr hi)
    exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ht,hi⟩))
  refine (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add (count_short (show T ⊆ quadruples S from sdiff_subset) ?_) card_image_le))
  rintro ⟨a,b,c,d⟩ ht
  obtain ⟨h,hn⟩ := mem_sdiff.mp ht
  simp only [quadruples,mem_filter,mem_product] at h
  obtain ⟨⟨ha,hb,hc,hd⟩,he⟩ := h
  change a ≤ A*y ∨ d ≤ Q*G*G^2 ∨ G < a.gcd d ∨ ∃ g : ℕ, G < g ∧ g^2 ∣ d
  by_contra! hbad
  obtain ⟨hbig,hdb,hg,hs⟩ := hbad
  obtain ⟨q,hq,hQq,hqd,hsq,hcop⟩ := exists_squarefree_divisor
    (mem_sm.mp ha).1.1 hd hQ hy hdb hg
    (fun t ht => le_of_not_gt (fun hgt => hs t hgt ht))
  have hAa := (Nat.le_mul_of_pos_right A hy).trans hbig.le
  obtain ⟨u,hu,hAu,hua⟩ := exists_smooth_divisor ha hA hAa hy
  let v := a/u
  have hvd : v ∣ a := Nat.div_dvd_of_dvd hua
  have huv : u*v = a := Nat.mul_div_cancel' hua
  have hv : v ∈ sm (X/A) y :=
    mem_sm_of_dvd ha hvd ((Nat.div_le_div_right (mem_sm.mp ha).1.2).trans
      (Nat.div_le_div_left hAu hA))
  have hmod : u*v+b ≡ c [MOD q] := by
    rw [huv,he]
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hqd).add_left c
  apply hn
  refine mem_image.mpr ⟨(u,v,b,c),mem_biUnion.mpr ⟨q,?_,?_⟩,?_⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hQq⟩,hsq⟩
  · have hz : d/q ∈ sm (X/Q) y := mem_sm_of_dvd hd (Nat.div_dvd_of_dvd hqd)
      ((Nat.div_le_div_right (mem_sm.mp hd).1.2).trans (Nat.div_le_div_left hQq hQ))
    refine mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,mem_product.mpr ⟨hb,hc⟩⟩⟩,
       hmod,hcop.of_dvd_left hua,hcop.of_dvd_left hvd⟩,d/q,hz,?_⟩
    change u*v+b = c+q*(d/q)
    rw [huv,he,Nat.mul_div_cancel' hqd]
  · simp only [recover,huv,he,Nat.add_sub_cancel_left]

#print axioms short_count
#print axioms lift_cover
end SmoothEnergy.Tree.Rise

/-! Two block estimates combined with the exact lift. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset Exact
open Mix (localFactor avoid_units mul4)

variable {q Q U V X y : ℕ} {b D : ℝ}

noncomputable def coeff (U V X y Q : ℕ) (D b H : ℝ) :=
  box U y Q * box V y Q * ((sm X y).card:ℝ)^(3/4:ℝ) * (64 * H)^(1/12:ℝ) *
    (D * ((Q*y:ℕ):ℝ)^b)

set_option maxHeartbeats 1000000 in
theorem block_count (hQ : 0 < Q) (hd : 0 < D) (hb : 0 < b)
    (hprod : AllProducts localFactor D b) (hq : q ∈ sfmods Q y)
    (U V X : ℕ) (Z : Finset ℕ) (i j : ℕ × ℕ) :
    ((slice (units (sm U y) q) (units (sm V y) q)
      (block (sm X y) q i) (block (sm X y) q j) Z q).card : ℝ) ≤
    coeff U V X y Q D b (addEnergy Z Z) * (4 * total (sm X y) q)^(1/2:ℝ) := by
  obtain ⟨hmod,hs⟩ := mem_filter.mp hq
  obtain ⟨hsq,hlo⟩ := mem_filter.mp hmod
  have hup := (mem_sm.mp hsq).1.2
  have hpr := (hprod q hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg q) (Nat.cast_le.mpr hup) hb.le) hd.le)
  have hu : units (sm U y) q ⊆ sm U y := filter_subset _ _
  have hv : units (sm V y) q ⊆ sm V y := filter_subset _ _
  obtain ⟨hi,hip,hib,hiw⟩ := block_data (sm X y) hs i
  obtain ⟨hj,hjp,hjb,hjw⟩ := block_data (sm X y) hs j
  refine (slice_bound hs _ _ _ _ i j).trans ?_
  have h := tensor (by positivity) (by positivity) (by positivity) (by positivity)
    (fun _ h => Nat.prime_of_mem_primeFactors (mem_toList.mp h))
    (avoid_units _ _) (avoid_units _ _) (bounded_sm hs hu) (bounded_sm hs hv) hib hjb
  have hi' := norm_le (e:=1/4) (by norm_num) (by norm_num) (by positivity) (width_pos i)
      hs hi hip (weighted_mass hi hiw)
  have hj' := norm_le (e:=1/2) (by norm_num) le_rfl (by positivity) (width_pos j)
      hs hj hjp (weighted_mass hj hjw)
  have hh := mul4 (box_le hQ hs hlo hu) (box_le hQ hs hlo hv) hi' hj'
    (norm_nonneg (by positivity)) (norm_nonneg (by positivity))
    (norm_nonneg (width_pos i).le) (norm_nonneg (width_pos j).le)
  have ht := total_nn (sm X y) q
  refine (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right hh (Mix.prod_nonneg _))) (cost_nn i j Z)).trans ?_
  unfold coeff
  rw [mul_right_comm _ (D * _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpr (by unfold box; positivity))
  have hi₀ := width_pos i
  have hj₀ := width_pos j
  rw [cost,div_mul_eq_mul_div,div_le_iff₀ (by positivity),pow_mul,
    show (1/4:ℝ)/3=1/12 by norm_num,show (1/2:ℝ)/3=1/6 by norm_num,
    show (3/4:ℝ)=(1-1/4-2/3*(1/4))+(1-1/2-2/3*(1/2)) by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg (sm X y).card) (by norm_num) (by norm_num)]
  have hpow : (4*total (sm X y) q)^(1/2:ℝ) =
      (4*total (sm X y) q)^(2/3*(1/4):ℝ) * (4*total (sm X y) q)^(2/3*(1/2):ℝ) := by
    rw [← Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num)]
    norm_num
  rw [hpow]
  exact le_of_eq (by ring)

theorem modulus_count {E : ℝ} (hQ : 0 < Q) (hd : 0 < D) (hb : 0 < b)
    (hprod : AllProducts localFactor D b) (hq : q ∈ sfmods Q y) (U V X : ℕ) (Z : Finset ℕ)
    (hlog : ((Nat.log 2 X:ℝ)+2)^4 ≤ E) :
    ((lifted (sm U y) (sm V y) (sm X y) Z q).card : ℝ) ≤
    E * coeff U V X y Q D b (addEnergy Z Z) * (4 * total (sm X y) q)^(1/2:ℝ) := by
  classical
  let I := range (Nat.log 2 X + 2) ×ˢ range (Nat.log 2 X + 2)
  let L := fun k : (ℕ × ℕ) × (ℕ × ℕ) =>
    slice (units (sm U y) q) (units (sm V y) q)
      (block (sm X y) q k.1) (block (sm X y) q k.2) Z q
  have hx : (sm X y).card ≤ X := (card_filter_le _ _).trans (by simp)
  have hs := (mem_filter.mp hq).2
  have hint : lifted (sm U y) (sm V y) (sm X y) Z q ⊆ (I ×ˢ I).biUnion L := by
    intro t ht
    obtain ⟨ha,hz⟩ := mem_filter.mp ht
    obtain ⟨hm,he,hu,hv⟩ := mem_filter.mp ha
    simp only [mem_product] at hm
    obtain ⟨i,hi,hi'⟩ := block_cover hs hx _ hm.2.2.1
    obtain ⟨j,hj,hj'⟩ := block_cover hs hx _ hm.2.2.2
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hm.1,hu⟩,mem_product.mpr ⟨mem_filter.mpr ⟨hm.2.1,hv⟩,
        mem_product.mpr ⟨hi',hj'⟩⟩⟩,he⟩,hz⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hint).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun k _ => block_count hQ hd hb hprod hq U V X Z k.1 k.2).trans ?_
  have ht := total_nn (sm X y) q
  rw [sum_const,nsmul_eq_mul,mul_assoc E]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold coeff box; positivity)
  simp only [I,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact (le_of_eq (by ring)).trans hlog

#print axioms modulus_count

end SmoothEnergy.Tree.Rise

/-! Energy at the original height and at the smooth cofactor height. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset Exact
open Mix (localFactor)

variable {X Q y A G : ℕ} {E D b H L : ℝ}

noncomputable def mainTerm (U V X y Q : ℕ) (E D b H : ℝ) :=
  E * coeff U V X y Q D b H *
    (((sm (Q*y) y).card:ℝ)^(1/2:ℝ) * (4 * budget X y Q E)^(1/2:ℝ))

theorem good_sum (hq : 0 < Q) (hy : 0 < y)
    (hE : 1 ≤ E) (hd : 0 < D) (hb : 0 < b) (hprod : AllProducts localFactor D b)
    (hsize : Q*y ≤ X)
    (hcard : ∀ Z : ℕ, Z ≤ X → ((sm Z y).card : ℝ) ≤ (Z:ℝ)^(1-1/2:ℝ) * E)
    (hsum : ∑ g ∈ sm X y, (g:ℝ)^(-(1-1/2:ℝ)) ≤ E)
    (hdiv : ∀ q : ℕ, 0 < q → q ≤ X → (q.divisors.card:ℝ) ≤ E)
    (hlog : ((Nat.log 2 X:ℝ)+2)^4 ≤ E) (U V : ℕ) (hZ : energy (X/Q) y ≤ H) :
    (∑ q ∈ sfmods Q y, ((lifted (sm U y) (sm V y) (sm X y) (sm (X/Q) y) q).card : ℝ)) ≤
      mainTerm U V X y Q E D b H := by
  have he := zero_lt_one.trans_le hE
  have hcnt : (sfmods Q y).card ≤ (sm (Q*y) y).card :=
    (card_filter_le _ _).trans (card_filter_le _ _)
  rw [show (1-1/2:ℝ) = 1/2 by norm_num] at hcard hsum
  have hw := total_sum hq hy hsize hE hcard hdiv hsum
  refine (sum_le_sum fun _ h => modulus_count hq hd hb hprod h U V X (sm (X/Q) y) hlog).trans ?_
  rw [← mul_sum, mainTerm]
  rw [← count_mathlib]
  have hz : 0 ≤ H := le_trans (show 0 ≤ energy (X/Q) y by unfold energy; positivity) hZ
  refine mul_le_mul ?_ ?_ (sum_nonneg fun q _ => Real.rpow_nonneg
    (mul_nonneg (by norm_num) (total_nn _ _)) _) (by unfold coeff box; positivity)
  · unfold coeff
    apply mul_le_mul_of_nonneg_left _ he.le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by unfold box; positivity)
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hZ (by norm_num)) (by norm_num)
  have hn (q : ℕ) := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (total_nn (sm X y) q)
  refine (concave_sum (sfmods Q y) _ hn).trans ?_
  rw [← mul_sum]
  have ht := sum_nonneg (s:=sfmods Q y) fun q _ => total_nn (sm X y) q
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hcnt) (by norm_num))
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hw (by norm_num)) (by norm_num))
    (by positivity) (by positivity)

/-- Small entries, common or square divisors, and the remaining count. -/
noncomputable def bound (X y A Q G : ℕ) (E D b H L : ℝ) :=
  let α : ℝ := 1-1/2
  ((sm (A*y) y).card : ℝ) * ((sm X y).card : ℝ)^2 +
    L^(3/4:ℝ) * ((sm (Q*G*G^2) y).card:ℝ)^(3/4:ℝ) +
    2 * ((X : ℝ)^α * E)^3 * (G : ℝ)^(-α) * E +
    mainTerm (A*y) (X/A) X y Q E D b H

theorem energy_le_bound (hx : 0 < X) (hy : 0 < y) (ha : 0 < A) (hq : 0 < Q)
    (hg : 0 < G) (hE : 1 ≤ E) (hd : 0 < D) (hb : 0 < b)
    (hprod : AllProducts localFactor D b) (hsize : Q*y ≤ X)
    (hdiv : ∀ q : ℕ, 0 < q → q ≤ X → (q.divisors.card:ℝ) ≤ E)
    (hlog : ((Nat.log 2 X:ℝ)+2)^4 ≤ E)
    (hcard : ∀ Z : ℕ, Z ≤ X → ((sm Z y).card : ℝ) ≤ (Z:ℝ)^(1-1/2:ℝ) * E)
    (hsum : ∑ g ∈ sm X y, (g:ℝ)^(-(1-1/2:ℝ)) ≤ E)
    (hZ : energy (X/Q) y ≤ H) (hL : energy X y ≤ L) :
    energy X y ≤ bound X y A Q G E D b H L := by
  have hα : (0:ℝ) < 1-1/2 := by norm_num
  have h := (Nat.cast_le (α:=ℝ)).mpr (lift_cover (X:=X) (G:=G) ha hq hy)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h
  apply h.trans
  have hs := short_count (sm X y) (sm (Q*G*G^2) y)
  rw [← count_mathlib] at hs
  have hs' := hs.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (show 0 ≤ energy X y by unfold energy; positivity) hL (by norm_num : (0:ℝ) ≤ 3/4))
    (by positivity))
  exact add_le_add (add_le_add (add_le_add le_rfl hs') (tail_cost hα hg hx (zero_lt_one.trans_le hE) hcard hsum))
    ((Nat.cast_le.mpr card_biUnion_le).trans (by
      rw [Nat.cast_sum]
      exact good_sum hq hy hE hd hb hprod hsize hcard hsum hdiv hlog _ _ hZ))

#print axioms energy_le_bound

end SmoothEnergy.Tree.Rise

/-! Preserve the integer smoothness cutoff when passing to the quotient height. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Filter Topology

theorem recut {ι : Type} {l : Filter ι} {X Z : ι → ℕ} {K : ι → ℝ} {a : ℝ}
    (hz : Scale l X Z a) (ha : 0 < a) (hk : Tendsto K l (𝓝 2)) :
    ∃ J : ι → ℝ, Tendsto J l (𝓝 2) ∧ ∀ᶠ i in l, cut Z J i = cut X K i := by
  have hx : Tendsto (fun i => Real.log (X i)) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hz.height)
  have hw : Tendsto (fun i => Real.log (Z i)) l atTop :=
    Real.tendsto_log_atTop.comp (hz.toTop ha)
  have hr : Tendsto (fun i => Real.log (Real.log (X i)) / Real.log (Real.log (Z i))) l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hz.lim.log ha.ne').div_atTop (Real.tendsto_log_atTop.comp hw))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hx.eventually (eventually_gt_atTop 0), hw.eventually (eventually_gt_atTop 1)]
      with i hxi hwi
    rw [Function.comp_apply, Real.log_div (zero_lt_one.trans hwi).ne' hxi.ne', sub_div,
      div_self (Real.log_pos hwi).ne', sub_sub_cancel]
  refine ⟨fun i => Real.log (Real.log (X i)) / Real.log (Real.log (Z i)) * K i,
    by simpa only [one_mul] using hr.mul hk, ?_⟩
  filter_upwards [hx.eventually (eventually_gt_atTop 0), hw.eventually (eventually_gt_atTop 1)]
    with i hxi hwi
  unfold cut
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hwi), Real.rpow_def_of_pos hxi,
    ← mul_assoc, mul_div_cancel₀ _ (Real.log_pos hwi).ne']

#print axioms recut
end SmoothEnergy.Tree.Rise

/-! Use the fourth cofactor to improve an existing saving. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset Filter Topology Mix

private theorem logs {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((Nat.log 2 X:ℝ)+2)^4 ≤ (X:ℝ)^ε := by
  filter_upwards [polylog he] with X h
  have ha : ((Nat.log 2 X:ℝ)+2)^4 ≤ (2 * ((Nat.log 2 X:ℝ)+2))^4 :=
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)] :
      (1:ℝ) ≤ (Nat.log 2 X:ℝ)+2) (by decide : 4 ≤ 4)).trans
      (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)]) _)
  exact ha.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 200)).trans
    (by linarith only [h]))

private theorem all_divisors {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, 0 < q → q ≤ X → (q.divisors.card:ℝ) ≤ (X:ℝ)^ε := by
  obtain ⟨D,hD⟩ := divisor_bound_const (half_pos he)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop D), eventually_gt_atTop 0] with n hn hn₀ q hq hqn
  refine (hD q hq.ne').trans ((mul_le_mul hn
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hqn) (half_pos he).le)
    (by positivity) (by positivity)).trans_eq ?_)
  rw [← Real.rpow_add (by positivity), add_halves]

variable {ι : Type} {l : Filter ι}

def Saves (l : Filter ι) (η : ℝ) : Prop :=
  ∀ {X : ι → ℕ} {K : ι → ℝ}, Tendsto X l atTop → Tendsto K l (𝓝 2) →
    ∀ᶠ i in l, energy (X i) (cut X K i) ≤
      ((sm (X i) (cut X K i)).card : ℝ)^3 * (X i : ℝ)^(-η)

set_option maxHeartbeats 1600000 in
theorem improve {η g : ℝ} (hg : 0 < g) (hg' : g < 3/46) (prev : Saves l g)
    (hη : 0 < η) (hη' : η < 1/16+g/24) : Saves l η := by
  intro X K hx hk
  have hk₁ : (1:ℝ) < 2 := one_lt_two
  obtain ⟨r,hr,hr'⟩ := exists_between hη'
  have hr₀ := hη.trans hr
  obtain ⟨ρ,hp,hρ'⟩ := exists_between
    (max_lt (by norm_num : (0:ℝ) < 1/2) (show 8*(r-g/24) < 1/2 by linarith only [hr']))
  obtain ⟨hρ₀,hρ⟩ := max_lt_iff.mp hp
  have hgρ := mul_lt_mul_of_pos_left hρ' hg
  let ε := (r-η)/10
  have he : 0 < ε := div_pos (sub_pos.mpr hr) (by norm_num)
  have hbρ : (ε+ε)*ρ < ε := by linarith only [mul_lt_mul_of_pos_left hρ' he]
  obtain ⟨D,hd,hprod⟩ := prime_product_le_slack (b:=ε) he local_nonneg
    ((polylog he).mono fun _ hi _ => hi)
  have hX := Rate.base hx
  have hA := Rate.pick hx (by norm_num : (0:ℝ) < 1/2)
  have hQ := Rate.pick hx hρ₀
  have hG := Rate.pick hx (by norm_num : (0:ℝ) < 2/15)
  have hE := hX.power ε
  have hy := Rate.heightRate hx hk hk₁
  have hU := hA.prod hy
  have hV := hX.quotient hA (by norm_num)
  have hN := hX.count hk hk₁ one_pos
  have hNU := hU.count hk hk₁ (by norm_num)
  have hNV := hV.count hk hk₁ (by norm_num)
  have hZ := hX.quotient hQ (by linarith only [hρ'])
  have hz : 0 < 1-ρ := by linarith only [hρ']
  have hNZ := hZ.count hk hk₁ hz
  have hH := (hNZ.pow 3).mul (hZ.power (-g))
  have hL := (hN.pow 3).mul (hX.power (-(1/18:ℝ)))
  have hQy := hQ.prod hy
  have hM := hQy.count hk hk₁ (by linarith only [hρ₀])
  have hsmall := ((hQ.prod hG).prod (hG.natpow 2)).count hk hk₁ (by push_cast; linarith only [hρ₀])
  have h₁ := (hNU.mul (hN.pow 2)).sum ((hL.power (3/4)).mul (hsmall.power (3/4)))
  have h₂ := (((Rate.constant hx (show (0:ℝ) < 2 by norm_num)).mul
    (((hX.power (1-1/2)).mul hE).pow 3)).mul (hG.power (-(1-1/2)))).mul hE
  have hu := ((hU.prod hy).quotient hQ (by linarith only [hρ'])).fiber hk hk₁ (by linarith only [hρ'])
  have hv := ((hV.prod hy).quotient hQ (by linarith only [hρ'])).fiber hk hk₁ (by linarith only [hρ'])
  have hA₁ := (hNU.power (1-1/4)).mul (hu.power (1/4))
  have hA₂ := (hNV.power (1-1/4)).mul (hv.power (1/4))
  have hc := (((hA₁.mul hA₂).mul (hN.power (3/4))).mul
    (((Rate.constant hx (show (0:ℝ) < 64 by norm_num)).mul hH).power (1/12))).mul
      ((Rate.constant hx hd).mul (hQy.power (ε+ε)))
  have hT := ((hN.pow 2).plus (hN.mul hQy) (by push_cast; linarith only [hρ'])).mul (hE.pow 2)
  have h₄ := (hE.mul hc).mul ((hM.power (1/2)).mul
    (((Rate.constant hx (show (0:ℝ) < 4 by norm_num)).mul hT).power (1/2)))
  have hh := (h₁.sum h₂).sum h₄
  have hcmp := hh.cmp ((hN.pow 3).mul (hX.power (-η))) (by
    rw [max_lt_iff,max_lt_iff,max_lt_iff]
    push_cast
    have heq : ε = (r-η)/10 := rfl
    repeat' apply And.intro
    all_goals linarith only [hr,hr',hρ,hρ',hbρ,heq,hgρ,hg',hr₀])
  obtain ⟨J,hJ,hcut⟩ := recut hZ hz hk
  have hprev := prev (tendsto_natCast_atTop_iff.mp (hZ.toTop hz)) hJ
  have hbase := Exact.path hx hk (by norm_num : (0:ℝ) < 1/18) (by norm_num)
  filter_upwards [hcmp,hX.natPos,hy.natPos,hA.natPos,hQ.natPos,hG.natPos,
    hQy.onNat hX (by linarith only [hρ']),card_sm_alpha_le hx hk hk₁ he,
    sum_sm_alpha_le hx hk hk₁ he, hx.eventually (logs he),hx.eventually (all_divisors he),hprev,hcut,hbase]
    with i hi hxi hyi ha hq hg hqy hcard hsum hlog hn hpi hci hbi
  rw [hci] at hpi
  have he' := Real.one_le_rpow (show (1:ℝ) ≤ X i by exact_mod_cast hxi) he.le
  exact (energy_le_bound hxi hyi ha hq hg he' hd (add_pos he he)
    hprod hqy.le hn hlog hcard hsum hpi hbi).trans hi.le

#print axioms improve

end SmoothEnergy.Tree.Rise

/-! At the square of the logarithm, with real heights and inclusive cutoffs. -/
set_option autoImplicit false
namespace SmoothEnergy.Tree.Rise
open Finset Filter Topology

/-- Iterate strictly inside the gain map, without assuming a uniform threshold in the iteration count. -/
theorem path {ι : Type} {l : Filter ι} {X : ι → ℕ} {K : ι → ℝ} {η : ℝ}
    (hx : Tendsto X l atTop) (hk : Tendsto K l (𝓝 2))
    (hη : 0 < η) (hη' : η < 3/46) :
    ∀ᶠ i in l, energy (X i) (cut X K i) ≤
      ((sm (X i) (cut X K i)).card : ℝ)^3 * (X i : ℝ)^(-η) := by
  let g (n : ℕ) : ℝ := 3/46 - (1/100)*(1/2:ℝ)^n
  have hlo (n : ℕ) : 0 < g n := by
    have h : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold g
    linarith
  have hhi (n : ℕ) : g n < 3/46 := sub_lt_self _ (by positivity)
  have hall (n : ℕ) : Saves l (g n) := by
    induction n with
    | zero =>
      intro f J hf hJ
      exact Exact.path hf hJ (hlo _) (by norm_num [g])
    | succ n ih =>
      refine improve (hlo n) (hhi n) ih (hlo _) ?_
      unfold g
      rw [pow_succ]
      linarith only [show (0:ℝ) < (1/2:ℝ)^n by positivity]
  have ht : Tendsto g atTop (𝓝 (3/46)) := by
    have hh := (tendsto_const_nhds (x:=(3/46:ℝ))).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (1/100))
    rw [mul_zero,sub_zero] at hh
    exact hh
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hη')).exists
  have hp : η < g n := hn
  exact improve (hlo n) (hhi n) (hall n) hη (by linarith only [hp,hhi n]) hx hk

#print axioms path

theorem mathlib_square_log {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      let S := Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊Real.log x ^ (2:ℕ)⌋₊+1)
      (Finset.addEnergy S S : ℝ) ≤ (S.card : ℝ)^3 * x^(ε - 3/46) := by
  obtain ⟨η,hη,hη'⟩ := exists_between
    (max_lt (by norm_num : (0:ℝ) < 3/46) (sub_lt_self (3/46:ℝ) he))
  have ht := real_path_of_nat (X:=fun x : ℝ => x) (l:=atTop)
    (K:=fun _ => (2:ℝ)) tendsto_id tendsto_const_nhds
    (max_lt_iff.mp hη).1 hη' (fun hf hk => path hf hk)
  filter_upwards [ht,eventually_ge_atTop 1] with x h hx
  dsimp only at h ⊢
  rw [Real.rpow_two] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
    (by linarith only [(max_lt_iff.mp hη).2])) (by positivity))

open scoped Classical in
/-- Count ordered additive quadruples with the smoothness condition expanded. -/
theorem square_log {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      let S := (Icc 1 ⌊x⌋₊).filter fun n =>
        ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ Real.log x ^ (2:ℕ)
      (#{t ∈ S ×ˢ S ×ˢ S ×ˢ S | t.1+t.2.1=t.2.2.1+t.2.2.2} : ℝ) ≤
        (S.card : ℝ)^3 * x^(ε - 3/46) := by
  filter_upwards [mathlib_square_log he,eventually_gt_atTop 1] with x h hx
  have ht := exact_cut hx 2
  rw [set_mathlib,Real.rpow_two] at ht
  dsimp only at h
  rw [← ht,← count_mathlib] at h
  unfold smoothSet at h
  simp only [Real.rpow_two] at h
  exact h

#print axioms mathlib_square_log
#print axioms square_log

end SmoothEnergy.Tree.Rise

#print axioms SmoothEnergy.real_path_of_nat
#check SmoothEnergy.Tree.Rise.mathlib_square_log
#check SmoothEnergy.Tree.Rise.square_log
