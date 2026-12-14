import OMAStatements.S_oeis_a387045

-- Credit: @nixhound
namespace OMA.R_oeis_a387045_R1
open OMA.S_oeis_a387045

/-- A disk which cannot grow while preserving its count has three noncollinear
boundary lattice sites. It suffices to test displacements of length less than one. -/
def H1 : Prop := ∀ x y r : ℝ, 0 < r →
  (∀ a b s : ℝ, (a-x)^2+(b-y)^2 < 1 → r < s → cnt a b s ≠ cnt x y r) →
  ∃ p u v : ℤ × ℤ,
    u.1*v.2-u.2*v.1 ≠ 0 ∧
    ∀ z ∈ ({p, p+u, p+v} : Set (ℤ × ℤ)),
      ((z.1:ℝ)-x)^2+((z.2:ℝ)-y)^2 = r^2

/-- Perturbing the center separates tied boundary distances. Every intermediate
count can then be realized at a radius arbitrarily close to the given one. -/
def H2 : Prop := ∀ (k : ℕ) (x y r : ℝ), 0 < r → cnt x y r < k →
  k < Set.ncard {p : ℤ × ℤ | ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2 ≤ r^2} →
  ∀ t < r, ∃ s ∈ radii k, t < s

/-- Arithmetic shell gaps. All tests use rational squared distances. One center
has fewer than k interior sites; no rational center has exactly k, and each
closed disk has more than k sites. -/
def H3 : Prop :=
  let distSq (a b : ℚ) (p : ℤ × ℤ) := ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2
  Set.Infinite {k : ℕ | ∃ T : ℚ, 0 < T ∧
    (∃ a b : ℚ, Set.ncard {p | distSq a b p < T} < k) ∧
    ∀ a b : ℚ, Set.ncard {p | distSq a b p < T} ≠ k ∧
      k < Set.ncard {p | distSq a b p ≤ T}}

lemma rational_center {x y r : ℝ} {p u v : ℤ × ℤ}
    (det : u.1*v.2-u.2*v.1 ≠ 0)
    (h : ∀ z ∈ ({p, p+u, p+v} : Set (ℤ × ℤ)),
      ((z.1:ℝ)-x)^2+((z.2:ℝ)-y)^2 = r^2) :
    ∃ a b : ℚ, (a:ℝ) = x ∧ (b:ℝ) = y := by
  let offset (w : ℤ × ℤ) : ℤ := 2*(p.1*w.1+p.2*w.2)+w.1^2+w.2^2
  have hp := h p (by simp)
  have line (w : ℤ × ℤ) (hw : p+w ∈ ({p, p+u, p+v} : Set (ℤ × ℤ))) :
      2*x*w.1+2*y*w.2 = (offset w : ℝ) := by
    have hh := h (p+w) hw
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add] at hh
    dsimp [offset]; push_cast; linarith only [hh,hp]
  have hu := line u (by simp)
  have hv := line v (by simp)
  let D := 2*(u.1*v.2-u.2*v.1)
  have hn : (D:ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by dsimp [D]; exact mul_ne_zero (by decide) det)
  refine ⟨((offset u*v.2-offset v*u.2 : ℤ):ℚ)/D,
    ((u.1*offset v-v.1*offset u : ℤ):ℚ)/D, ?_, ?_⟩ <;>
    push_cast <;> apply (div_eq_iff hn).2 <;> dsimp only [D] <;> push_cast
  · linear_combination -(v.2:ℝ)*hu+(u.2:ℝ)*hv
  · linear_combination (v.1:ℝ)*hu-(u.1:ℝ)*hv

lemma shell_lt (a b T : ℚ) : {p : ℤ × ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<T} =
    {p : ℤ × ℤ | ((p.1:ℝ)-a)^2+((p.2:ℝ)-b)^2<T} := by
  ext p; simp only [Set.mem_setOf_eq]; norm_cast

lemma shell_le (a b T : ℚ) : {p : ℤ × ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2≤T} =
    {p : ℤ × ℤ | ((p.1:ℝ)-a)^2+((p.2:ℝ)-b)^2≤T} := by
  ext p; simp only [Set.mem_setOf_eq]; norm_cast

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a387045.main := by
  intro support perturb gaps
  apply gaps.mono
  rintro k ⟨T, hT, ⟨a,b,small⟩, allC⟩ ⟨r,⟨hr,x,y,hk⟩,largest⟩
  change cnt x y r = k at hk
  dsimp only at small allC
  rw [shell_lt] at small
  have closed := (allC a b).2
  rw [shell_le] at closed
  have pos : 0 < (T:ℝ) := by exact_mod_cast hT
  let R := Real.sqrt T
  have hR : 0 < R := Real.sqrt_pos.2 pos
  have sqR : R^2 = (T:ℝ) := Real.sq_sqrt pos.le
  have below : R ≤ r := by
    by_contra! h
    have near := perturb k a b R hR (by simpa only [cnt,sqR] using small) (by simpa only [sqR] using closed) r h
    obtain ⟨s,hs,hrs⟩ := near
    exact (not_lt_of_ge (largest s hs)) hrs
  obtain ⟨p,u,v,det,onCircle⟩ := support x y r hr (by
    intro X Y s _ hrs he
    exact (not_lt_of_ge (largest s ⟨hr.trans hrs,X,Y,he.trans hk⟩)) hrs)
  obtain ⟨A,B,rfl,rfl⟩ := rational_center det onCircle
  obtain ⟨ne,more⟩ := allC A B
  rw [shell_lt] at ne
  rw [shell_le] at more
  rcases below.eq_or_lt with he|hlt
  · subst r; exact ne (by simpa only [cnt,sqR] using hk)
  · have fin : {p : ℤ × ℤ | ((p.1:ℝ)-A)^2+((p.2:ℝ)-B)^2<r^2}.Finite := by
      by_contra hi
      have zero := Set.Infinite.ncard hi
      change Set.ncard _ = k at hk
      omega
    have inc : (T:ℝ)<r^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0<r+R by linarith)]
    exact (not_lt_of_ge (hk ▸ Set.ncard_le_ncard (fun p hp => lt_of_le_of_lt hp inc) fin)) more

end OMA.R_oeis_a387045_R1
