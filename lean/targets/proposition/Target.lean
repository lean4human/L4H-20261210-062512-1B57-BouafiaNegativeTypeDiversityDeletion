import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.InformationTheory.Hamming

open scoped BigOperators

def BouafiaDiversityDeletion.NegativeType {n : ℕ} [MetricSpace (Fin n)] : Prop :=
  ∃ m : ℕ, ∃ f : Fin n → EuclideanSpace ℝ (Fin m),
    Function.Injective f ∧
    ∀ i j : Fin n, dist (f i) (f j) = Real.sqrt (dist i j)

noncomputable def BouafiaDiversityDeletion.similarity {n : ℕ} [MetricSpace (Fin n)] :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-dist i j)

noncomputable def BouafiaDiversityDeletion.weighting {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if hi : i ∈ A then
    (((Z.submatrix (fun i : A => i.val) (fun j : A => j.val)))⁻¹).mulVec
      (fun _ => 1) ⟨i, hi⟩
  else 0

noncomputable def BouafiaDiversityDeletion.active {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℝ) : ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | k + 1 => (BouafiaDiversityDeletion.active Z k).filter
      (fun i => 0 < BouafiaDiversityDeletion.weighting Z (BouafiaDiversityDeletion.active Z k) i)

def BouafiaDiversityDeletion.stopped {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  ∀ i : Fin n, 0 ≤ BouafiaDiversityDeletion.weighting Z (BouafiaDiversityDeletion.active Z k) i

def BouafiaDiversityDeletion.FirstStop {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  (∀ l : ℕ, l ≤ k →
    (BouafiaDiversityDeletion.active Z l).Nonempty ∧
    ((Z.submatrix (fun i : (BouafiaDiversityDeletion.active Z l) => i.val)
      (fun j : (BouafiaDiversityDeletion.active Z l) => j.val))).det ≠ 0) ∧
  (∀ l : ℕ, l < k → ¬ BouafiaDiversityDeletion.stopped Z l) ∧
  BouafiaDiversityDeletion.stopped Z k

noncomputable def BouafiaDiversityDeletion.mass {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ i, BouafiaDiversityDeletion.weighting Z (BouafiaDiversityDeletion.active Z k) i

noncomputable def BouafiaDiversityDeletion.output {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Fin n → ℝ :=
  fun i => BouafiaDiversityDeletion.weighting Z (BouafiaDiversityDeletion.active Z k) i /
    BouafiaDiversityDeletion.mass Z k

def BouafiaDiversityDeletion.DiversityMaximizing {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Prop :=
  (∃ μ : Convexity.StdSimplex ℝ (Fin n), ∀ i : Fin n, μ.weights i = p i) ∧
  ∀ ν : Convexity.StdSimplex ℝ (Fin n),
    (∑ i, ∑ j, Z i j * p j * p i) ≤ (∑ i, ∑ j, Z i j * ν.weights j * ν.weights i)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → ∀ metric : MetricSpace (Fin n),
    letI := metric
    BouafiaDiversityDeletion.NegativeType (n := n) →
      (∃ k : ℕ, BouafiaDiversityDeletion.FirstStop (BouafiaDiversityDeletion.similarity (n := n)) k) ∧
      ∀ k : ℕ, BouafiaDiversityDeletion.FirstStop (BouafiaDiversityDeletion.similarity (n := n)) k →
        0 < BouafiaDiversityDeletion.mass (BouafiaDiversityDeletion.similarity (n := n)) k ∧
        BouafiaDiversityDeletion.DiversityMaximizing (BouafiaDiversityDeletion.similarity (n := n))
          (BouafiaDiversityDeletion.output (BouafiaDiversityDeletion.similarity (n := n)) k)
