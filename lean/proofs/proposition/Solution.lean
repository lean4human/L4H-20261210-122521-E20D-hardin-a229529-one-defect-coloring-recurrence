-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229529Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical (Canonical)

private theorem hardinA229529_tailDefects_eq (H V : Finset (Fin 3 × Fin 3))
    (p : Fin 3 → Fin 3) (xs : List (Fin 3 → Fin 3)) :
    hardinA229529TailDefects H V p xs = DefectTransfer.tailDefects H V p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons t ts ih =>
      simp only [hardinA229529TailDefects, DefectTransfer.tailDefects,
        hardinA229529BondDefects, DefectTransfer.bondDefects, ih]

private theorem hardinA229529_defects_eq (H V : Finset (Fin 3 × Fin 3))
    (xs : List (Fin 3 → Fin 3)) :
    hardinA229529Defects H V xs = DefectTransfer.defects H V xs := by
  cases xs with
  | nil => rfl
  | cons p ps =>
      simp only [hardinA229529Defects, DefectTransfer.defects,
        hardinA229529BondDefects, DefectTransfer.bondDefects, hardinA229529_tailDefects_eq]

private theorem hardinA229529_count_eq (n : ℕ) :
    hardinA229529Count n = HardinA229529Strip.a n := by
  unfold hardinA229529Count HardinA229529Strip.a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goals by subsingletons.
  congr 2
  simp only [hardinA229529_defects_eq,
    hardinA229529Horizontal, HardinA229529Strip.horizontal, HardinA229581Strip.horizontal,
    hardinA229529Between, HardinA229529Strip.between,
    hardinA229529Antidiagonal, HardinA229581Strip.antidiagonal,
    hardinA229529Canonical, Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  simp only [hardinA229529_count_eq]
  exact HardinA229529Strip.result n
