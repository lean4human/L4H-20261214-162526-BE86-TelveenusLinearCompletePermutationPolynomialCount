import Target
import Mathlib

private abbrev CompleteAffine (R : Type*) [CommRing R] :=
  {f : Polynomial R // f.natDegree = 1 ∧ Function.Bijective (fun x => f.eval x) ∧
    Function.Bijective (fun x => (f + Polynomial.X).eval x)}

private theorem no_linear_polynomials_at_modulus_one :
    Nat.card (CompleteAffine (QuadraticAlgebra (ZMod 1) (-3) 0)) = 0 := by
  let R := QuadraticAlgebra (ZMod 1) (-3) 0
  let : Subsingleton R :=
    (QuadraticAlgebra.equivProd (-3 : ZMod 1) 0).injective.subsingleton
  let : IsEmpty (CompleteAffine R) := ⟨fun f => by
    have h := Polynomial.natDegree_of_subsingleton (p := f.val)
    omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

private theorem positive_linear_count_at_modulus_five :
    0 < Nat.card (CompleteAffine (QuadraticAlgebra (ZMod 5) (-3) 0)) := by
  let R := QuadraticAlgebra (ZMod 5) (-3) 0
  let : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
  let : Nontrivial R := inferInstanceAs (Nontrivial (QuadraticAlgebra (ZMod 5) (-3) 0))
  let : Finite R :=
    Finite.of_injective (QuadraticAlgebra.equivProd (-3 : ZMod 5) 0)
      (QuadraticAlgebra.equivProd (-3 : ZMod 5) 0).injective
  let : Finite (CompleteAffine R) :=
    Finite.of_injective
      (fun f : CompleteAffine R => (f.val.coeff 1, f.val.coeff 0)) (by
        intro f g eq
        apply Subtype.ext
        have h₁ : f.val.coeff 1 = g.val.coeff 1 := congrArg Prod.fst eq
        have h₀ : f.val.coeff 0 = g.val.coeff 0 := congrArg Prod.snd eq
        calc
          f.val = Polynomial.C (f.val.coeff 1) * Polynomial.X + Polynomial.C (f.val.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one (by rw [f.property.1])
          _ = Polynomial.C (g.val.coeff 1) * Polynomial.X + Polynomial.C (g.val.coeff 0) := by
            rw [h₁, h₀]
          _ = g.val := (Polynomial.eq_X_add_C_of_natDegree_le_one (by rw [g.property.1])).symm)
  have unitTwo : IsUnit (2 : R) := by
    have inverseTwo : (2 : ZMod 5) * 3 = 1 := by decide
    have h : IsUnit (2 : ZMod 5) := IsUnit.of_mul_eq_one 3 inverseTwo
    have mapped := h.map (algebraMap (ZMod 5) R)
    rw [map_ofNat] at mapped
    exact mapped
  have : Nonempty (CompleteAffine R) := ⟨⟨Polynomial.X, Polynomial.natDegree_X, by
    constructor
    · simpa only [Polynomial.eval_X] using
        (show Function.Bijective (fun x : R => x) from Function.bijective_id)
    · simpa only [Polynomial.eval_add, Polynomial.eval_X, two_mul] using
        (IsUnit.isUnit_iff_mulLeft_bijective.mp unitTwo)⟩⟩
  exact Nat.card_pos

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨c, hc⟩ := h 5 Nat.prime_five (by decide)
  have zero := hc 0
  change (Nat.card (CompleteAffine (QuadraticAlgebra (ZMod 1) (-3) 0)) : ℝ) =
    c * (5 : ℝ) ^ (2 * ((0 : ℕ) : ℤ) - 2) at zero
  rw [no_linear_polynomials_at_modulus_one] at zero
  norm_num at zero
  have cz : c = 0 := by linarith
  have one := hc 1
  change (Nat.card (CompleteAffine (QuadraticAlgebra (ZMod 5) (-3) 0)) : ℝ) =
    c * (5 : ℝ) ^ (2 * ((1 : ℕ) : ℤ) - 2) at one
  rw [cz, zero_mul] at one
  have positive : (0 : ℝ) < Nat.card (CompleteAffine (QuadraticAlgebra (ZMod 5) (-3) 0)) := by
    exact_mod_cast positive_linear_count_at_modulus_five
  linarith
