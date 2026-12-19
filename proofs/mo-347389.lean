import OMAStatements.S_mo_347389
open OMA.S_mo_347389 Matrix

namespace FrobeniusOpt
variable {n : ℕ}
def ip (S T : Mat n) := (S*T.transpose).trace
def G (X Y S T : Mat n) := (S*X*T*Y.transpose).trace

theorem positive (A : Mat n) : 0 ≤ ip A A := by
  change 0 ≤ ∑ i, ∑ j, A i j * A i j
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem ipsym (A B : Mat n) : ip A B = ip B A := by
  rw [ip, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, ip]

theorem ipI : ip (1 : Mat n) 1 = n := by simp [ip]
theorem ip_trans (A : Mat n) : ip A.transpose A.transpose = ip A A := by
  simp only [ip,Matrix.transpose_transpose]
  exact Matrix.trace_mul_comm _ _

theorem ip_orth_left {X : Mat n} (hx : orthogonal X) (A : Mat n) :
    ip (X*A) (X*A) = ip A A := by
  simp only [ip,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ _ X.transpose, Matrix.trace_mul_comm, Matrix.mul_assoc (A*A.transpose) X.transpose X,
    hx.1, mul_one]

theorem ip_orth_right {Y : Mat n} (hy : orthogonal Y) (A : Mat n) :
    ip (A*Y.transpose) (A*Y.transpose) = ip A A := by
  simp only [ip,Matrix.transpose_mul,Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Y.transpose,hy.1,one_mul]

theorem ip_add_l (A B C : Mat n) : ip (A+B) C = ip A C + ip B C := by simp [ip,add_mul]
theorem ip_sub_l (A B C : Mat n) : ip (A-B) C = ip A C - ip B C := by simp [ip,sub_mul]
theorem ip_smul_l (t : ℝ) (A B : Mat n) : ip (t • A) B = t * ip A B := by simp [ip,Matrix.smul_mul]
theorem ip_add_r (A B C : Mat n) : ip A (B+C) = ip A B + ip A C := by simp [ip,mul_add]
theorem ip_sub_r (A B C : Mat n) : ip A (B-C) = ip A B - ip A C := by simp [ip,mul_sub]
theorem ip_smul_r (t : ℝ) (A B : Mat n) : ip A (t • B) = t * ip A B := by simp [ip,Matrix.mul_smul]

theorem young (S T : Mat n) (a b : ℝ) :
    2*a*b*ip S T ≤ a^2*ip S S+b^2*ip T T := by
  have h := positive (a • S - b • T)
  simp only [ip_sub_l,ip_sub_r,ip_smul_l,ip_smul_r] at h
  rw [ipsym T S] at h
  linarith

theorem gYoung {X Y : Mat n} (hx : orthogonal X) (hy : orthogonal Y)
    (S T : Mat n) (a b : ℝ) :
    2*a*b*G X Y S T ≤ a^2*ip S S+b^2*ip T T := by
  have h := young S (X*T*Y.transpose).transpose a b
  rw [ip_trans,ip_orth_right hy,ip_orth_left hx] at h
  simpa only [G,ip,Matrix.transpose_transpose,Matrix.mul_assoc] using h

theorem sandwich {X Y A B : Mat n} (hx : orthogonal X) (hy : orthogonal Y)
    (hAB : A^2-A*B-B^2=0) :
    let P := X.transpose*A
    let R := (B*Y.transpose).transpose
    ip P R = G X Y P P - G X Y R R := by
  let P := X.transpose*A
  let R := (B*Y.transpose).transpose
  have hA : X*P=A := by rw [show P=X.transpose*A from rfl,← Matrix.mul_assoc,hx.2,one_mul]
  have hRt : R.transpose=B*Y.transpose := Matrix.transpose_transpose _
  have hB : R.transpose*Y=B := by rw [hRt, Matrix.mul_assoc,hy.1,mul_one]
  have e1 : (X.transpose*(A*A)*Y.transpose).trace = G X Y P P := by
    change _ = (P*X*P*Y.transpose).trace
    rw [Matrix.mul_assoc P X P, hA, ← Matrix.mul_assoc X.transpose]
  have e2 : (X.transpose*(A*B)*Y.transpose).trace = ip P R := by
    rw [ip, hRt, ← Matrix.mul_assoc X.transpose,Matrix.mul_assoc]
  have e3 : (X.transpose*(B*B)*Y.transpose).trace = G X Y R R := by
    calc
      _ = ((X.transpose*R.transpose)*(Y*R.transpose)).trace := by
        rw [Matrix.mul_assoc X.transpose, Matrix.mul_assoc B B, ← hRt, ← hB]
        simp only [Matrix.mul_assoc]
      _ = ((Y*R.transpose)*(X.transpose*R.transpose)).trace := Matrix.trace_mul_comm _ _
      _ = G X Y R R := by
        rw [← Matrix.trace_transpose]
        simp [G, Matrix.transpose_mul,Matrix.mul_assoc]
  have h := congrArg (fun C : Mat n => (X.transpose*C*Y.transpose).trace) hAB
  simp only [pow_two,mul_sub,sub_mul, Matrix.trace_sub,mul_zero,zero_mul,Matrix.trace_zero,
    e1,e2,e3] at h
  change ip P R = _
  linarith

theorem diff_est {X Y : Mat n} (hx : orthogonal X) (hy : orthogonal Y)
    {P R : Mat n} (h : ip P R = G X Y P P - G X Y R R)
    {k : ℝ} (hk : 0 < k) (he : k^2+4*k=1) :
    k^2*ip (P+R) (P+R) ≤ ip (P-R) (P-R) := by
  let C := P+R
  let D := P-R
  have hg : 2*(G X Y C D+G X Y D C) = ip C C-ip D D := by
    simp only [C,D,G,add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,
      ip_add_l,ip_add_r,ip_sub_l,ip_sub_r] at h ⊢
    rw [ipsym R P]
    linarith
  have h1 := gYoung hx hy C D k 1
  have h2 := gYoung hx hy D C 1 k
  change k^2*ip C C ≤ ip D D
  have H : (2+k)*(k^2*ip C C-ip D D) ≤ 0 := by
    linear_combination (norm := ring_nf) h1+h2-k*hg+(k*ip C C)*he <;> norm_num
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right H (by linarith))

theorem objective {X Y A B : Mat n} (hx : orthogonal X) (hy : orthogonal Y) :
    frobSq (A-X)+frobSq (B-Y) =
    ip (X.transpose*A-1) (X.transpose*A-1) +
    ip ((B*Y.transpose).transpose-1) ((B*Y.transpose).transpose-1) := by
  have hxt : orthogonal X.transpose := by simpa [orthogonal] using And.intro hx.2 hx.1
  have u := ip_orth_left hxt (A-X)
  have v := ip_orth_right hy (B-Y)
  rw [mul_sub,hx.1] at u
  rw [sub_mul,hy.2] at v
  have e : (B*Y.transpose).transpose-1=(B*Y.transpose-1).transpose := by simp
  rw [e,ip_trans,u,v]
  rfl

theorem lower {X Y A B : Mat n} (hx : orthogonal X) (hy : orthogonal Y)
    (hab : A^2-A*B-B^2=0) :
    (n:ℝ)*(1-2/Real.sqrt 5) ≤ frobSq (A-X)+frobSq (B-Y) := by
  let P := X.transpose*A
  let R := (B*Y.transpose).transpose
  let k := Real.sqrt 5-2
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hp : 0 < k := by dsimp [k]; nlinarith [Real.sqrt_nonneg 5]
  have hk : k^2+4*k=1 := by dsimp [k]; nlinarith
  have hD := diff_est hx hy (sandwich hx hy hab) hp hk
  change k^2*ip (P+R) (P+R) ≤ ip (P-R) (P-R) at hD
  let C := P+R
  have hobj : 2*(frobSq (A-X)+frobSq (B-Y)) =
      ip (C-(2:ℝ) • 1) (C-(2:ℝ) • 1)+ip (P-R) (P-R) := by
    rw [objective hx hy]
    change 2*(ip (P-1) (P-1)+ip (R-1) (R-1)) = _
    simp only [C,ip_sub_l,ip_sub_r,ip_smul_l,ip_smul_r,ip_add_l,ip_add_r]
    ring
  have H := positive ((1+k^2) • C - (2:ℝ) • (1 : Mat n))
  have goalbound : 4*k^2*(n:ℝ) ≤ (1+k^2)*(2*(frobSq (A-X)+frobSq (B-Y))) := by
    rw [hobj]
    change k^2*ip C C ≤ _ at hD
    simp only [ip_sub_l,ip_sub_r,ip_smul_l,ip_smul_r,ipI] at H hD ⊢
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1+k^2) (sub_nonneg.mpr hD)]
  have hcoeff : (1+k^2)*2*(1-2/Real.sqrt 5)=4*k^2 := by
    dsimp [k]
    field_simp
    linear_combination (norm := ring_nf) (-2*Real.sqrt 5+4)*hs
  apply le_of_mul_le_mul_left (a := (1+k^2)*2) _ (by positivity)
  calc
    _ = 4*k^2*(n:ℝ) := by rw [← hcoeff]; ring
    _ ≤ _ := by linarith only [goalbound]

end FrobeniusOpt

theorem OMA.solution : type_of% @OMA.S_mo_347389.main := by
  intro n _
  let r := Real.sqrt 5
  let a := (1+3/r)/2
  let b := (1+1/r)/2
  have hs : r^2=5 := Real.sq_sqrt (by norm_num)
  have hn : r≠0 := by dsimp [r]; positivity
  have eq : a^2-a*b-b^2=0 := by dsimp [a,b]; field_simp [hn]; nlinarith
  have ev : (a-1)^2+(b-1)^2=1-2/r := by dsimp [a,b]; field_simp [hn]; nlinarith
  have h1 : orthogonal (1 : Mat n) := by simp [orthogonal]
  refine ⟨⟨a • 1,b • 1,1,1,?_,h1,h1,?_⟩,?_⟩
  · simp only [pow_two,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,← sub_smul]
    rw [show a*a-b*a-b*b=0 by nlinarith [eq]] <;> simp
  · have f (c : ℝ) : frobSq (c • (1:Mat n)-1)=(c-1)^2*(n:ℝ) := by
      rw [show c • (1:Mat n)-1=(c-1) • 1 by rw [sub_smul,one_smul]]
      change FrobeniusOpt.ip _ _ = _
      rw [FrobeniusOpt.ip_smul_l,FrobeniusOpt.ip_smul_r,FrobeniusOpt.ipI]
      ring
    rw [f,f]
    change (n:ℝ)*(1-2/r)=_
    rw [← ev]; ring
  · rintro _ ⟨A,B,X,Y,he,hx,hy,rfl⟩
    exact FrobeniusOpt.lower hx hy he
