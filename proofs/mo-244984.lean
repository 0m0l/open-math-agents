import OMAStatements.S_mo_244984

namespace OMA.S_mo_244984
open Real Finset

private theorem shift_sum (n : ℕ) (f : ℕ → ℝ) (h : f n=f 0) :
    ∑ i ∈ range n,f (i+1) = ∑ i ∈ range n,f i := by
  have h1 := sum_range_succ' f n
  have h2 := sum_range_succ f n
  rw [h2,h] at h1
  linarith

/-- The sharp adjacency bound on a path, with endpoint values zero. -/
theorem path_sine_bound (n : ℕ) (hn : 3 ≤ n) (x : ℕ → ℝ) (h0 : x 0=0) (hend : x n=0) :
    ∑ i ∈ range n,x i*x (i+1) ≤ cos (π/n)*∑ i ∈ range n,(x i)^2 := by
  let θ := π/n
  let v (i : ℕ) := sin (i*θ)
  let y (i : ℕ) := x i/v i
  have hnr : (0:ℝ)<n := by exact_mod_cast (by omega : 0 < n)
  have vt0 : v 0=0 := by simp [v]
  have vtn : v n=0 := by
    change sin ((n:ℝ)*(π/n))=0
    rw [show (n:ℝ)*(π/n)=π by field_simp, sin_pi]
  have vpos {i : ℕ} (hi : 0 < i) (hin : i < n) : 0 < v i := by
    apply sin_pos_of_pos_of_lt_pi
    · dsimp [θ]; positivity
    · change (i:ℝ)*(π/n)<π
      rw [← mul_div_assoc,div_lt_iff₀ hnr]
      have hh : (i:ℝ)<n := by exact_mod_cast hin
      nlinarith [mul_pos (sub_pos.mpr hh) pi_pos]
  have vnn {i : ℕ} (hi : i≤n) : 0≤v i := by
    rcases eq_or_lt_of_le hi with rfl|hh
    · rw [vtn]
    · by_cases h : i=0
      · simp [h,vt0]
      · exact (vpos (by omega) hh).le
  have xy {i : ℕ} (hi : i≤n) : x i=v i*y i := by
    by_cases h : i=0
    · simp [h,h0,vt0]
    by_cases hN : i=n
    · simp [hN,hend,vtn]
    dsimp [y]
    field_simp [(vpos (by omega : 0 < i) (by omega : i < n)).ne']
  have vrec (k : ℕ) : v (k+2)+v k=2*cos θ*v (k+1) := by
    dsimp [v]
    push_cast
    rw [show ((k:ℝ)+2)*θ=((k:ℝ)+1)*θ+θ by ring,
        show (k:ℝ)*θ=((k:ℝ)+1)*θ-θ by ring,sin_add,sin_sub]
    ring
  let A (i : ℕ) := v i*v (i+1)*(y i)^2
  let B (i : ℕ) := v (i-1)*v i*(y i)^2
  have hshift : ∑ i ∈ range n,B (i+1) = ∑ i ∈ range n,B i := shift_sum n B (by simp [B,vtn,vt0])
  have he (i : ℕ) (hi : i < n) : 2*(x i*x (i+1)) ≤ A i+B (i+1) := by
    rw [xy (by omega : i≤n),xy (by omega : i+1≤n)]
    simp only [A,B,Nat.add_sub_cancel]
    nlinarith only [mul_nonneg (mul_nonneg (vnn (by omega : i≤n)) (vnn (by omega : i+1≤n)))
      (sq_nonneg (y i-y (i+1)))]
  have hc (i : ℕ) (hi : i < n) : A i+B i=2*cos θ*(x i)^2 := by
    rw [xy (by omega : i≤n)]
    cases i with
    | zero => simp [A,B,vt0]
    | succ k =>
      simp only [A,B,Nat.add_sub_cancel]
      linear_combination v (k+1)*(y (k+1))^2*vrec k
  have hh := sum_le_sum (s := range n) fun i hi => he i (mem_range.mp hi)
  rw [← mul_sum,sum_add_distrib,hshift,← sum_add_distrib] at hh
  have hh' := sum_congr (s₁ := range n) rfl fun i hi => hc i (mem_range.mp hi)
  rw [hh',← mul_sum] at hh
  change _ ≤ cos θ*_
  linarith

private theorem rotate_sum (f : ℕ → ℝ) (n j : ℕ) (hf : ∀ i,f (i+n)=f i) :
    (∑ i ∈ range n,f (j+i))=∑ i ∈ range n,f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    simpa [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      shift_sum n (fun i => f (j+i)) (by simpa using hf j)

private theorem tangent_period (a : ℝ) (P) : tangentDist (a+2*π) P=tangentDist a P := by
  simp [tangentDist,projection]
private theorem chord_period (a b : ℝ) (P) :
    chordDist (a+2*π) (b+2*π) P=chordDist a b P := by
  unfold chordDist
  rw [show (b+2*π-(a+2*π))/2=(b-a)/2 by ring,
    show (a+2*π+(b+2*π))/2=(a+b)/2+2*π by ring]
  simp [projection]

private theorem tangent_vertex (a t : ℝ) :
    tangentDist a (vertex t)=2*sin ((a-t)/2)^2 := by
  change 1-(cos t*cos a+sin t*sin a)=_
  rw [show cos t*cos a+sin t*sin a=cos (a-t) by rw [cos_sub]; ring,
    show a-t=2*((a-t)/2) by ring, cos_two_mul_eq_one_sub]
  ring_nf

private theorem chord_vertex (a b t : ℝ) :
    chordDist a b (vertex t)=2*sin ((a-t)/2)*sin ((b-t)/2) := by
  change cos ((b-a)/2)-(cos t*cos ((a+b)/2)+sin t*sin ((a+b)/2))=_
  rw [show cos t*cos ((a+b)/2)+sin t*sin ((a+b)/2)=cos ((a+b)/2-t) by rw [cos_sub]; ring,cos_sub_cos,
    show ((b-a)/2+((a+b)/2-t))/2=(b-t)/2 by ring,
    show ((b-a)/2-((a+b)/2-t))/2= -((a-t)/2) by ring,sin_neg]
  ring

private theorem at_vertex (n : ℕ) (hn : 3 ≤ n) (t : ℕ → ℝ) (ht : ∀ i,t (i+n)=t i+2*π) (j : ℕ) :
    ∑ i ∈ range n,chordDist (t i) (t (i+1)) (vertex (t j)) ≤
      cos (π/n)*∑ i ∈ range n,tangentDist (t i) (vertex (t j)) := by
  let f i := chordDist (t i) (t (i+1)) (vertex (t j))
  let g i := tangentDist (t i) (vertex (t j))
  let s i := sin ((t (j+i)-t j)/2)
  have hper (i) : f (i+n)=f i := by
    dsimp [f]
    rw [show i+n+1=(i+1)+n by omega,ht,ht,chord_period]
  have hgper (i) : g (i+n)=g i := by dsimp [g]; rw [ht,tangent_period]
  have hbound := path_sine_bound n hn s (by simp [s]) (by simp [s,ht])
  change (∑ i ∈ range n,f i) ≤ cos (π/n)*∑ i ∈ range n,g i
  rw [← rotate_sum f n j hper,← rotate_sum g n j hgper]
  have h1 (i) : f (j+i)=2*(s i*s (i+1)) := by simp only [f,s,chord_vertex,Nat.add_assoc]; ring
  have h2 (i) : g (j+i)=2*(s i)^2 := tangent_vertex _ _
  simp only [h1,h2,← mul_sum]
  linarith

private lemma at_point (n : ℕ) (t w : ℕ → ℝ) (_hw : ∑ i ∈ range n,w i=1) (a : ℝ) :
    projection a (point n t w)= ∑ j ∈ range n,w j*projection a (vertex (t j)) := by
  unfold point vertex projection
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

private theorem affine_distances (n : ℕ) (t w : ℕ → ℝ) (hw : ∑ i ∈ range n,w i=1) (a b : ℝ) :
    chordDist a b (point n t w) = ∑ j ∈ range n,w j*chordDist a b (vertex (t j)) ∧
    tangentDist a (point n t w) = ∑ j ∈ range n,w j*tangentDist a (vertex (t j)) := by
  constructor <;> simp only [chordDist,tangentDist,at_point n t w hw,mul_sub,
    sum_sub_distrib,← sum_mul,hw,one_mul,mul_one]

private theorem inequality (n : ℕ) (hn : 3 ≤ n) (t w : ℕ → ℝ) (ht : ∀ i,t (i+n)=t i+2*π)
    (hw0 : ∀ i < n, 0≤w i) (hw : ∑ i ∈ range n,w i=1) :
    ∑ i ∈ range n,chordDist (t i) (t (i+1)) (point n t w) ≤
      cos (π/n)*∑ i ∈ range n,tangentDist (t i) (point n t w) := by
  simp only [(affine_distances n t w hw _ _).1,(affine_distances n t w hw _ 0).2]
  rw [sum_comm (f := fun i j => w j*chordDist (t i) (t (i+1)) (vertex (t j))),
      sum_comm (f := fun i j => w j*tangentDist (t i) (vertex (t j))),mul_sum]
  apply sum_le_sum
  intro j hj
  rw [←mul_sum,←mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (at_vertex n hn t ht j) (hw0 j (mem_range.mp hj))

/-- The oriented unit-normal formulas are nonnegative throughout the closed polygon. -/
theorem distances_nonnegative (n : ℕ) (t w : ℕ → ℝ) (hmono : Monotone t)
    (ht : ∀ i,t (i+n)=t i+2*π) (hw0 : ∀ i < n,0≤w i) (hw : ∑ i ∈ range n,w i=1)
    (i : ℕ) (hi : i < n) :
    0 ≤ chordDist (t i) (t (i+1)) (point n t w) ∧
    0 ≤ tangentDist (t i) (point n t w) := by
  rw [(affine_distances n t w hw _ _).1,(affine_distances n t w hw (t i) 0).2]
  constructor <;> apply sum_nonneg <;> intro j hj <;> apply mul_nonneg (hw0 j (mem_range.mp hj))
  · rw [chord_vertex]
    have hjn := mem_range.mp hj
    have hs (a b : ℕ) (hab : a≤b) (hba : b≤a+n) : 0 ≤ sin ((t b-t a)/2) := by
      apply sin_nonneg_of_nonneg_of_le_pi
      · linarith [hmono hab]
      · have h := hmono hba; rw [ht] at h; linarith
    by_cases hji : j ≤ i
    · have h1 := hs j i hji (by omega)
      have h2 := hs j (i+1) (by omega) (by omega)
      positivity
    · have h1 := hs i j (by omega) (by omega)
      have h2 := hs (i+1) j (by omega) (by omega)
      rw [show (t i-t j)/2= -((t j-t i)/2) by ring,
          show (t (i+1)-t j)/2= -((t j-t (i+1))/2) by ring,sin_neg,sin_neg]
      nlinarith [mul_nonneg h1 h2]
  · rw [tangent_vertex]; positivity

private theorem regular (n : ℕ) (hn : 3 ≤ n) (t : ℕ → ℝ) (P : ℝ × ℝ)
    (ht : ∀ i,t (i+1)=t i+2*π/n) :
    ∑ i ∈ range n,chordDist (t i) (t (i+1)) P = cos (π/n)*∑ i ∈ range n,tangentDist (t i) P := by
  let a : ℝ := 2*π/n
  have hnr : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hha : a/2=π/n := by dsimp [a]; ring
  have hpos : sin (a/2)≠0 := by
    rw [hha]; apply (sin_pos_of_pos_of_lt_pi (by positivity) _).ne'
    rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos (sub_pos.mpr hnr) pi_pos]
  have hper : (n:ℝ)*a/2=π := by dsimp [a]; field_simp
  have hproj (b : ℝ) : ∑ i ∈ range n,projection (a*i+b) P=0 := by
    have hc := sin_mul_sum_cos n a b
    have hs := sin_mul_sum_sin n a b
    rw [hper,sin_pi,zero_mul] at hc hs
    have hc' := (mul_eq_zero.mp hc).resolve_left hpos
    have hs' := (mul_eq_zero.mp hs).resolve_left hpos
    simp only [projection,sum_add_distrib,← mul_sum,hc',hs',mul_zero,add_zero]
  have ht' (i : ℕ) : t i=a*i+t 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [ht i,ih]; push_cast; dsimp [a]; ring
  have hdiff (i : ℕ) : (t (i+1)-t i)/2=π/n := by rw [ht i]; ring
  have hmid (i : ℕ) : (t i+t (i+1))/2=a*i+(t 0+a/2) := by
    rw [ht i,ht' i]; dsimp [a]; ring
  simp only [chordDist,tangentDist,hdiff,hmid,sum_sub_distrib,hproj,sub_zero,
    sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [show (∑ i ∈ range n,projection (t i) P)=0 by
    convert hproj (t 0) using 2
    rename_i i hi
    rw [← ht' i]]
  ring

end OMA.S_mo_244984
open OMA.S_mo_244984

theorem OMA.solution : type_of% @OMA.S_mo_244984.main := by
  intro n t w hn _ ht hw0 hw
  exact ⟨inequality n hn t w ht hw0 hw,regular n hn t (point n t w)⟩
