import Mathlib

/-! The target uses the spectral definitions from TrureTuring at
0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5.
The singular-value definitions there credit Alex Meiburg's Physlib code (Apache-2.0). -/

open Matrix
open scoped ComplexOrder MatrixOrder

/-- The trace augmentation from Example 3.5. -/
def LinTraceAugmentation.augment {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  T + (((1 : ℝ) : ℂ) * T.trace) • 1

/-- Sorted square roots of the eigenvalues of the Gram matrix. -/
noncomputable def LinTraceAugmentation.singularValue {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (j : Fin (Fintype.card (Fin n))) : ℝ :=
  let values : Multiset ℝ := Finset.univ.val.map (fun i =>
    Real.sqrt ((isHermitian_mul_conjTranspose_self T.conjTranspose).eigenvalues i))
  let sorted := values.sort (· ≥ ·)
  sorted.get ⟨j.val, by
    rw [Multiset.length_sort]
    simpa [values] using j.isLt⟩

/-- The matrix geometric mean in the inverse-base CFC form. On the augmented
diagonal inputs it gives the positive definite mean or the zero-block value. -/
noncomputable def LinTraceAugmentation.geometricMean {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let S := cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) P⁻¹
  let R := cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) P⁻¹
  R * cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) (S * Q * S) * R

private theorem linTraceAugmentation_mean_isHermitian {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) ℂ) :
    (LinTraceAugmentation.geometricMean P Q).IsHermitian := by
  let S := cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) P⁻¹
  let R := cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) P⁻¹
  let M := cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) (S * Q * S)
  have hR : R.IsHermitian := cfc_predicate _ _
  have hM : M.IsHermitian := cfc_predicate _ _
  change (R * M * R)ᴴ = R * M * R
  rw [conjTranspose_mul, conjTranspose_mul, hR.eq, hM.eq, Matrix.mul_assoc]

/-- The augmented block matrix has Lin's g-property. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (A X B : Matrix (Fin n) (Fin n) ℂ)
    (_ : (fromBlocks A X Xᴴ B).PosSemidef) (j : Fin n),
    let i : Fin (Fintype.card (Fin n)) := ⟨j.val, by simpa using j.isLt⟩
    LinTraceAugmentation.singularValue (LinTraceAugmentation.augment X) i ≤
      (linTraceAugmentation_mean_isHermitian
        (LinTraceAugmentation.augment A) (LinTraceAugmentation.augment B)).eigenvalues₀ i
