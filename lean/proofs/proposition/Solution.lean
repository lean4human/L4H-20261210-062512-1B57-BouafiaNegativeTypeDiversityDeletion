-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Geometry.BouafiaNegativeTypeDiversityDeletionRefutation

open D5.S3.Geometry.BouafiaNegativeTypeDiversityDeletionRefutation

private theorem weighting_eq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    BouafiaDiversityDeletion.weighting Z = weighting Z := by
  rfl

private theorem active_eq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) :
    BouafiaDiversityDeletion.active Z = active Z := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Finset.ext
    intro i
    simp only [BouafiaDiversityDeletion.active, active, Finset.mem_filter, ih, weighting_eq Z]

private theorem firstStop_eq {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    BouafiaDiversityDeletion.FirstStop Z k = FirstStop Z k := by
  unfold BouafiaDiversityDeletion.FirstStop FirstStop BouafiaDiversityDeletion.stopped stopped
  rw [active_eq Z, weighting_eq Z]

private theorem similarity_eq {n : ℕ} [MetricSpace (Fin n)] :
    BouafiaDiversityDeletion.similarity (n := n) = similarity := by
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim,
    BouafiaDiversityDeletion.NegativeType, NegativeType,
    similarity_eq,
    firstStop_eq, BouafiaDiversityDeletion.mass, mass,
    BouafiaDiversityDeletion.output, output, active_eq, weighting_eq,
    BouafiaDiversityDeletion.DiversityMaximizing, DiversityMaximizing] using
    D5.S3.Geometry.BouafiaNegativeTypeDiversityDeletionRefutation.result
