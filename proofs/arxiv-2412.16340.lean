-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2412_16340

namespace OMA.Work

theorem periodic_of_factor
    {R : Type*} [CommRing R] (A : ℕ → AddSubgroup R)
    [SetLike.GradedMul A] {k i j : ℕ}
    (x : A k) (y : A i) (w : A j)
    (hx : OMA.S_arxiv_2412_16340.Periodic x)
    (hdeg : i + j = k)
    (hw : (y : R) * (w : R) = (x : R)) :
    OMA.S_arxiv_2412_16340.Periodic y := by
  constructor
  · intro hy
    apply hx.1
    rw [← hw, hy, zero_mul]
  · intro n
    constructor
    · intro a b hab
      have hab' : (y : R) * (a : R) = (y : R) * (b : R) :=
        congrArg Subtype.val hab
      apply (hx.2 n).1
      apply Subtype.ext
      change (x : R) * (a : R) = (x : R) * (b : R)
      calc
        (x : R) * (a : R) = (w : R) * ((y : R) * (a : R)) := by
          rw [← hw]
          ring
        _ = (w : R) * ((y : R) * (b : R)) := by rw [hab']
        _ = (x : R) * (b : R) := by
          rw [← hw]
          ring
    · intro b
      have hn : j + (i + n) = k + n := by omega
      let c : A (k + n) :=
        ⟨(w : R) * (b : R), by
          simpa only [hn] using
            (SetLike.mul_mem_graded w.property b.property)⟩
      obtain ⟨a, ha⟩ := (hx.2 n).2 c
      have ha' : (x : R) * (a : R) = (w : R) * (b : R) :=
        congrArg Subtype.val ha
      refine ⟨a, ?_⟩
      apply (hx.2 (i + n)).1
      apply Subtype.ext
      change (x : R) * ((y : R) * (a : R)) = (x : R) * (b : R)
      calc
        (x : R) * ((y : R) * (a : R)) =
            (y : R) * ((x : R) * (a : R)) := by ring
        _ = (y : R) * ((w : R) * (b : R)) := by rw [ha']
        _ = (x : R) * (b : R) := by
          rw [← hw]
          ring

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16340.main := by
  intro R _ A _ k x hx hmin i j y z hi hik h
  have hk : i + (k - i) = k := by omega
  have hf : ∃ w : A (k - i), (y : R) * (w : R) = (x : R) := by
    rcases h with ⟨hd, hp⟩ | ⟨hd, hp⟩
    · have hj : j = k - i := by omega
      subst j
      exact ⟨z, hp⟩
    · have hj : j = k + (k - i) := by omega
      subst j
      obtain ⟨w, hw⟩ := (hx.2 (k - i)).2 z
      have hw' : (x : R) * (w : R) = (z : R) :=
        congrArg Subtype.val hw
      let v : A k :=
        ⟨(y : R) * (w : R), by
          simpa only [hk] using
            (SetLike.mul_mem_graded y.property w.property)⟩
      have hv : v = x := by
        apply (hx.2 k).1
        apply Subtype.ext
        change (x : R) * ((y : R) * (w : R)) = (x : R) * (x : R)
        calc
          (x : R) * ((y : R) * (w : R)) =
              (y : R) * ((x : R) * (w : R)) := by ring
          _ = (y : R) * (z : R) := by rw [hw']
          _ = (x : R) ^ 2 := hp
          _ = (x : R) * (x : R) := by ring
      exact ⟨w, congrArg Subtype.val hv⟩
  obtain ⟨w, hw⟩ := hf
  exact hmin i hi hik y (OMA.Work.periodic_of_factor A x y w hx hk hw)
