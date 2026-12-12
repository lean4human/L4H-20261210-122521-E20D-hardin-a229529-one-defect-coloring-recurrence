-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229529Strip

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n
  have hcount (m : ℕ) :
      hardinA229529Count m = D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229529Strip.a m := by
    unfold hardinA229529Count D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229529Strip.a
    apply congrArg Finset.card
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> rfl
  simpa only [hcount] using D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229529Strip.result n
