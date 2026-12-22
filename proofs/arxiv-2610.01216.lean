import OMAStatements.S_arxiv_2610_01216
-- Credit: @Brean0
-- Extends @kenja-b desk notes with formal involution, rook-minus-1, and tail-interval proofs.
noncomputable section
open Matrix Metric OMA.S_arxiv_2610_01216
namespace MorleyProof
lemma q0 (x:Int):(x.natAbs:ℝ) = |(x:ℝ)| := by
  cases x with
  | ofNat n=>simp
  | negSucc n =>
    have hn : -((n:ℝ)+1) < 0:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    rw [Int.natAbs_negSucc,Int.cast_negSucc]
    push_cast
    rw [abs_of_neg hn]
    ring
section LinearAlgebra
lemma q1 {N:ℕ} {A:Matrix (Fin N) (Fin N) ℝ}
    (hker : ∀ v:Fin N→ℝ,A.mulVec v=0→v=0):IsUnit A:=by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hinj:Function.Injective A.mulVecLin:=by
    intro u v huv
    have h0:A.mulVec (u-v)=0:=by
      simp only [Matrix.mulVec_sub,sub_eq_zero]
      exact huv
    exact sub_eq_zero.mp (hker (u-v) h0)
  have hsurj:Function.Surjective A.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hinj
  choose b hb using fun j:Fin N=>hsurj (Pi.single j 1)
  let B:Matrix (Fin N) (Fin N) ℝ:=Matrix.of (fun i j=>b j i)
  have hAB:A*B=1:=by
    ext i j
    have hbj:=congr_fun (hb j) i
    simpa [Matrix.mul_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,B,Matrix.one_apply,
      Pi.single_apply,eq_comm] using hbj
  have hdet:A.det*B.det=1:=by
    rw [← Matrix.det_mul,hAB,Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B.det,hdet⟩
lemma q2 {N:ℕ} {M:Matrix (Fin N) (Fin N) ℝ}
    (hsdd : ∀ i:Fin N,∑ j ∈ Finset.univ.erase i,|M i j| < M i i):IsUnit M:=by
  refine q1 fun v hv=>?_
  by_contra hne
  have hne_exists : ∃ i:Fin N,v i ≠ 0:=by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hne_exists with ⟨i0,hi0⟩
  have hne_univ:(Finset.univ:Finset (Fin N)).Nonempty:=⟨i0,Finset.mem_univ i0⟩
  obtain ⟨i,_,himax⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin N)) (fun k => |v k|) hne_univ
  have hpos:0 < |v i| := lt_of_lt_of_le (abs_pos.mpr hi0) (himax i0 (Finset.mem_univ i0))
  have hrow:=congr_fun hv i
  simp only [Matrix.mulVec,dotProduct,Pi.zero_apply] at hrow
  have hsplit:M i i*v i+∑ j ∈ Finset.univ.erase i,M i j*v j=0:=by
    rw [← hrow,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : |M i i| * |v i| = |∑ j ∈ Finset.univ.erase i,M i j*v j| := by
    have h2:M i i*v i = -(∑ j ∈ Finset.univ.erase i,M i j*v j):=eq_neg_of_add_eq_zero_left hsplit
    rw [← abs_mul,h2,abs_neg]
  have h3 : |∑ j ∈ Finset.univ.erase i,M i j*v j| ≤
      ∑ j ∈ Finset.univ.erase i,|M i j| * |v i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (abs_nonneg _)
  rw [← Finset.sum_mul] at h3
  have hMpos:0 ≤ M i i:=by
    have hsum_nn:0 ≤ ∑ j ∈ Finset.univ.erase i,|M i j| :=
      Finset.sum_nonneg fun _ _=>abs_nonneg _
    exact le_of_lt (lt_of_le_of_lt hsum_nn (hsdd i))
  rw [abs_of_nonneg hMpos] at h1
  have hlt:(∑ j ∈ Finset.univ.erase i,|M i j|) * |v i| < M i i * |v i| :=
    mul_lt_mul_of_pos_right (hsdd i) hpos
  linarith
lemma q3 {N:ℕ} {L K:Matrix (Fin N) (Fin N) ℝ}
    (hsdd : ∀ i:Fin N,∑ j ∈ Finset.univ.erase i,|(L*K) i j| < (L*K) i i) :
    IsUnit K:=by
  have hLK:IsUnit (L*K):=q2 hsdd
  rw [Matrix.isUnit_iff_isUnit_det] at hLK ⊢
  rw [Matrix.det_mul] at hLK
  exact isUnit_of_mul_isUnit_right hLK
def q4 (n:ℕ):Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of fun i j=>(if i=j then (1:ℝ) else 0)-((↑n+1:ℝ)⁻¹)
lemma q5 (n:ℕ):(q4 n)ᵀ=q4 n:=by
  ext i j
  simp only [transpose_apply,q4,Matrix.of_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl
lemma q6 (n:ℕ):q4 n*q4 n=q4 n:=by
  ext i j
  simp only [mul_apply,q4,Matrix.of_apply]
  have hn:(↑n+1:ℝ) ≠ 0:=by positivity
  calc
    ∑ x:Fin (n+1),((if i=x then (1:ℝ) else 0)-(↑n+1:ℝ)⁻¹) *
        ((if x=j then (1:ℝ) else 0)-(↑n+1:ℝ)⁻¹)
      = ∑ x:Fin (n+1),
          ((if i=x then (1:ℝ) else 0)*(if x=j then (1:ℝ) else 0)
            - (if i=x then (1:ℝ) else 0)*(↑n+1:ℝ)⁻¹
            - (↑n+1:ℝ)⁻¹*(if x=j then (1:ℝ) else 0)
            + (↑n+1:ℝ)⁻¹*(↑n+1:ℝ)⁻¹):=by
          refine Finset.sum_congr rfl fun x _=>by ring
    _=(if i=j then (1:ℝ) else 0)-(↑n+1:ℝ)⁻¹ - (↑n+1:ℝ)⁻¹ +
          (↑n+1:ℝ)*((↑n+1:ℝ)⁻¹*(↑n+1:ℝ)⁻¹):=by
          have h1:(∑ x:Fin (n+1),(if i=x then (1:ℝ) else 0)*(if x=j then (1:ℝ) else 0))
              = if i=j then (1:ℝ) else 0:=by
            rw [Finset.sum_eq_single i]
            · simp
            · intro x _ hxi;simp [Ne.symm hxi]
            · intro hi;exact absurd (Finset.mem_univ i) hi
          have h2:(∑ x:Fin (n+1),(if i=x then (1:ℝ) else 0)*(↑n+1:ℝ)⁻¹)=(↑n+1:ℝ)⁻¹:=by
            rw [Finset.sum_eq_single i]
            · simp
            · intro x _ hxi;simp [Ne.symm hxi]
            · intro hi;exact absurd (Finset.mem_univ i) hi
          have h3:(∑ x:Fin (n+1),(↑n+1:ℝ)⁻¹*(if x=j then (1:ℝ) else 0))=(↑n+1:ℝ)⁻¹:=by
            rw [Finset.sum_eq_single j]
            · simp
            · intro x _ hxj;simp [hxj]
            · intro hj;exact absurd (Finset.mem_univ j) hj
          simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
            Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          rw [h1,h2,h3]
    _=(if i=j then (1:ℝ) else 0)-(↑n+1:ℝ)⁻¹:=by
          field_simp [hn];ring
lemma q7 (n:ℕ):(q4 n).PosSemidef:=by
  have hEq:q4 n=(q4 n)ᴴ*(1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)*q4 n:=by
    have hsymm:(q4 n)ᴴ=q4 n:=by
      ext i j
      simp only [conjTranspose_apply,star_trivial]
      exact congr_fun (congr_fun (q5 n) i) j
    rw [hsymm,Matrix.mul_one,q6]
  rw [hEq]
  exact (Matrix.PosSemidef.one).conjTranspose_mul_mul_same (q4 n)
lemma q8 (n:ℕ):(q4 n).rank=n:=by
  have htoLin:Matrix.toLin (Pi.basisFun ℝ (Fin (n+1))) (Pi.basisFun ℝ (Fin (n+1))) (q4 n) =
      (q4 n).mulVecLin:=by
    refine LinearMap.ext fun v=>funext fun i=>?_
    simp only [Matrix.toLin_apply,Pi.basisFun_repr,Pi.basisFun_apply,Matrix.mulVecLin_apply,
      Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq Finset.univ i,Finset.mem_univ,↓reduceIte]
  have hrk:(q4 n).rank=Module.finrank ℝ (LinearMap.range (q4 n).mulVecLin):=by
    rw [← htoLin]
    exact Matrix.rank_eq_finrank_range_toLin (q4 n) (Pi.basisFun ℝ (Fin (n+1))) (Pi.basisFun ℝ (Fin (n+1)))
  have hrn:=LinearMap.finrank_range_add_finrank_ker (q4 n).mulVecLin
  simp only [Module.finrank_pi,Fintype.card_fin] at hrn
  have hker:LinearMap.ker (q4 n).mulVecLin=Submodule.span ℝ {fun _:Fin (n+1)=>(1:ℝ)}:=by
    ext v
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨((↑n+1:ℝ)⁻¹)*∑ j:Fin (n+1),v j,funext fun i=>?_⟩
      have hi:=congr_fun hv i
      simp only [Matrix.mulVec,dotProduct,q4,Matrix.of_apply,Pi.zero_apply] at hi
      have hsum:(∑ x:Fin (n+1),((if i=x then (1:ℝ) else 0)-(↑n+1:ℝ)⁻¹)*v x)
          = v i-(↑n+1:ℝ)⁻¹*∑ x:Fin (n+1),v x:=by
        calc
          ∑ x:Fin (n+1),((if i=x then (1:ℝ) else 0)-(↑n+1:ℝ)⁻¹)*v x
            = ∑ x:Fin (n+1),((if i=x then v x else 0)-(↑n+1:ℝ)⁻¹*v x):=by
                refine Finset.sum_congr rfl fun x _=>by split_ifs <;> ring
          _=v i-(↑n+1:ℝ)⁻¹*∑ x:Fin (n+1),v x:=by
                rw [Finset.sum_sub_distrib,Finset.sum_ite_eq Finset.univ i v,if_pos (Finset.mem_univ i),
                  ← Finset.mul_sum]
      rw [hsum,sub_eq_zero] at hi
      simp [hi.symm]
    · rintro ⟨c,rfl⟩
      ext i
      simp only [Matrix.mulVec,dotProduct,q4,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,
        mul_one,Pi.zero_apply]
      have hn:(↑n+1:ℝ) ≠ 0:=by positivity
      calc
        ∑ x:Fin (n+1),((if i=x then (1:ℝ) else 0)-(↑n+1:ℝ)⁻¹)*c
          = ∑ x:Fin (n+1),((if i=x then c else 0)-(↑n+1:ℝ)⁻¹*c):=by
              refine Finset.sum_congr rfl fun x _=>by split_ifs <;> ring
        _=c-(↑n+1:ℝ)*((↑n+1:ℝ)⁻¹*c):=by
              rw [Finset.sum_sub_distrib,Finset.sum_ite_eq Finset.univ i (fun _=>c),
                if_pos (Finset.mem_univ i),Finset.sum_const,Finset.card_univ,Fintype.card_fin,
                nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        _=0:=by field_simp [hn];ring
  have hker_dim:Module.finrank ℝ (LinearMap.ker (q4 n).mulVecLin)=1:=by
    rw [hker,finrank_span_singleton]
    intro h
    have h0:=congr_fun h 0
    simp at h0
  omega
lemma q9 (n:ℕ) (d:Fin (n+1)→ℝ) :
    centeredWeight d =
      Matrix.diagonal d*q4 n*Matrix.diagonal d:=by
  ext i j
  simp only [centeredWeight,Matrix.mul_apply,Matrix.diagonal_apply,
    q4,Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      split_ifs with hij
      · subst hij;ring
      · ring
    · intro x _ hxi;simp [Ne.symm hxi]
    · intro hi;exact absurd (Finset.mem_univ i) hi
  · intro x _ hxj;simp [hxj]
  · intro hj;exact absurd (Finset.mem_univ j) hj
lemma q10 (n:ℕ) (d:Fin (n+1)→ℝ) (hd : ∀ i,d i ≠ 0) :
    (centeredWeight d).mulVec (fun i=>(d i)⁻¹)=0:=by
  ext i
  simp only [Matrix.mulVec,dotProduct,centeredWeight,Pi.zero_apply]
  have hn:(↑n+1:ℝ) ≠ 0:=by positivity
  calc
    ∑ j:Fin (n+1),((if i=j then d i ^ 2 else 0)-d i*d j/(↑n+1:ℝ))*(d j)⁻¹
      = ∑ j:Fin (n+1),((if i=j then d i else 0)-d i/(↑n+1:ℝ)):=by
          refine Finset.sum_congr rfl fun j _=>?_
          have hdj:=hd j
          split_ifs with hij
          · subst hij;field_simp [hdj,hn]
          · field_simp [hdj,hn];ring
    _=d i-(↑n+1:ℝ)*(d i/(↑n+1:ℝ)):=by
          rw [Finset.sum_sub_distrib,Finset.sum_ite_eq Finset.univ i (fun _=>d i),
            if_pos (Finset.mem_univ i),Finset.sum_const,Finset.card_univ,Fintype.card_fin,
            nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _=0:=by field_simp [hn];simp
lemma q11 {n:ℕ} (K:ShapeMatrix n)
    (d S:Fin (n+1)→ℝ)
    (hsymm : ∀ i j,K i j=K j i)
    (hdiag : ∀ i,K i i=1)
    (hoff : ∀ i j,i ≠ j→1 < K i j∧K i j < 2)
    (hd : ∀ i,0 < d i)
    (hS : ∀ i,0 < S i)
    (hunitK:IsUnit K)
    (hgram:normalGram K=(4:ℝ) • (K*centeredWeight d*K))
    (hker:(normalGram K).mulVec S=0) :
    HasRegularMorley K:=by
  have hDdet:IsUnit (Matrix.diagonal d).det:=by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _=>ne_of_gt (hd i))
  have hKdet:IsUnit K.det:=(Matrix.isUnit_iff_isUnit_det K).mp hunitK
  have hKh:Kᴴ=K:=by
    ext i j
    simp [Matrix.conjTranspose_apply,hsymm j i]
  have hC_psd:(centeredWeight d).PosSemidef:=by
    rw [q9]
    have hDh:(Matrix.diagonal d)ᴴ=Matrix.diagonal d:=by
      ext i j;simp only [Matrix.conjTranspose_apply,Matrix.diagonal_apply,star_trivial]
      split_ifs with h1 h2 h2
      · subst h1;rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    have htmp:=(q7 n).conjTranspose_mul_mul_same (Matrix.diagonal d)
    rwa [hDh] at htmp
  have hH_psd:(normalGram K).PosSemidef:=by
    rw [hgram]
    refine Matrix.PosSemidef.smul ?_ (by norm_num:(0:ℝ) ≤ 4)
    have htmp:=hC_psd.conjTranspose_mul_mul_same K
    rwa [hKh] at htmp
  have hC_rank:(centeredWeight d).rank=n:=by
    rw [q9]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hDdet]
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hDdet]
    exact q8 n
  have hH_rank:(normalGram K).rank=n:=by
    rw [hgram]
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num:(4:ℝ) ≠ 0))]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hKdet]
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hKdet]
    exact hC_rank
  exact ⟨hsymm,hdiag,hoff,hH_psd,hH_rank,⟨S,hS,hker⟩,⟨d,hd,hgram⟩⟩
lemma q12 {n:ℕ} (K:ShapeMatrix n)
    (d S:Fin (n+1)→ℝ) (hd : ∀ i,d i ≠ 0)
    (hgram:normalGram K=(4:ℝ) • (K*centeredWeight d*K))
    (hdKS : ∀ i,d i*(K.mulVec S i)=1) :
    (normalGram K).mulVec S=0:=by
  have hKS:K.mulVec S=fun i=>(d i)⁻¹:=by
    ext i
    exact eq_inv_of_mul_eq_one_right (hdKS i)
  rw [hgram,Matrix.smul_mulVec,Matrix.mul_assoc,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,hKS,q10 n d hd,Matrix.mulVec_zero,smul_zero]
end LinearAlgebra
section Banach
lemma q13 {m:ℕ} (F:(Fin m→ℝ)→(Fin m→ℝ))
    (C J₀ : Matrix (Fin m) (Fin m) ℝ) (R:ℝ) (hR:0 < R)
    (remBound:Fin m→ℝ) (hrem_nn : ∀ i,0 ≤ remBound i)
    (h_disp : ∀ i,|(C.mulVec (F 0)) i| ≤ R/2)
    (h_contr : ∀ i,(∑ j:Fin m,|(1-C*J₀) i j|)+remBound i ≤ 1/2)
    (h_rem : ∀ x ∈ Metric.closedBall (0:Fin m→ℝ) R,
      ∀ y ∈ Metric.closedBall (0:Fin m→ℝ) R,∀ i,
      |(C.mulVec (F x-F y-J₀.mulVec (x-y))) i| ≤ remBound i*dist x y) :
    ∃ x ∈ Metric.closedBall (0:Fin m→ℝ) R,F x=0:=by
  let s:Set (Fin m→ℝ):=Metric.closedBall 0 R
  let T:(Fin m→ℝ)→(Fin m→ℝ):=fun x=>x-C.mulVec (F x)
  have hT_lip : ∀ x ∈ s,∀ y ∈ s,dist (T x) (T y) ≤ (1/2:ℝ)*dist x y:=by
    intro x hx y hy
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hEq:(T x-T y) i =
        ((1-C*J₀).mulVec (x-y)) i-(C.mulVec (F x-F y-J₀.mulVec (x-y))) i:=by
      simp only [T,Pi.sub_apply,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_sub,
        Matrix.mulVec_mulVec]
      ring
    rw [hEq]
    have h1 : |((1-C*J₀).mulVec (x-y)) i| ≤ (∑ j:Fin m,|(1-C*J₀) i j|)*dist x y:=by
      simp only [Matrix.mulVec,dotProduct]
      calc
        |∑ j:Fin m,(1-C*J₀) i j*(x-y) j|
          ≤ ∑ j:Fin m,|(1-C*J₀) i j*(x-y) j| := Finset.abs_sum_le_sum_abs _ _
        _=∑ j:Fin m,|(1-C*J₀) i j| * |(x-y) j| := by
            refine Finset.sum_congr rfl fun j _=>abs_mul _ _
        _ ≤ ∑ j:Fin m,|(1-C*J₀) i j| * dist x y:=by
            refine Finset.sum_le_sum fun j _=>?_
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [dist_eq_norm]
            exact norm_le_pi_norm (x-y) j
        _=(∑ j:Fin m,|(1-C*J₀) i j|)*dist x y:=by rw [← Finset.sum_mul]
    have h2 : |(C.mulVec (F x-F y-J₀.mulVec (x-y))) i| ≤ remBound i*dist x y :=
      h_rem x hx y hy i
    calc
      |((1-C*J₀).mulVec (x-y)) i-(C.mulVec (F x-F y-J₀.mulVec (x-y))) i|
        ≤ |((1-C*J₀).mulVec (x-y)) i| + |(C.mulVec (F x-F y-J₀.mulVec (x-y))) i| := abs_sub _ _
      _ ≤ (∑ j:Fin m,|(1-C*J₀) i j|)*dist x y+remBound i*dist x y:=add_le_add h1 h2
      _=((∑ j:Fin m,|(1-C*J₀) i j|)+remBound i)*dist x y:=by ring
      _ ≤ (1/2:ℝ)*dist x y:=mul_le_mul_of_nonneg_right (h_contr i) dist_nonneg
  have h0s:(0:Fin m→ℝ) ∈ s:=by simp [s,hR.le]
  have hT_disp0:dist (T 0) 0 ≤ R/2:=by
    rw [dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simpa [T,Real.norm_eq_abs] using h_disp i
  have hs_maps:Set.MapsTo T s s:=by
    intro x hx
    have hdx:dist x 0 ≤ R:=hx
    change dist (T x) 0 ≤ R
    calc
      dist (T x) 0 ≤ dist (T x) (T 0)+dist (T 0) 0:=dist_triangle _ _ _
      _ ≤ (1/2:ℝ)*dist x 0+R/2:=add_le_add (hT_lip x hx 0 h0s) hT_disp0
      _ ≤ (1/2:ℝ)*R+R/2 :=
        add_le_add (mul_le_mul_of_nonneg_left hdx (by norm_num:(0:ℝ) ≤ 1/2)) le_rfl
      _=R:=by ring
  let Khalf:NNReal:=⟨1/2,by norm_num⟩
  have hKhalf_lt:Khalf < 1:=by change (1/2:ℝ) < 1;norm_num
  have hCW:ContractingWith Khalf (hs_maps.restrict T s s):=by
    refine ⟨hKhalf_lt,?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    exact hT_lip x.1 x.2 y.1 y.2
  have hcomp:IsComplete s:=Metric.isClosed_closedBall.isComplete
  have hed:edist (0:Fin m→ℝ) (T 0) ≠ ⊤:=edist_ne_top _ _
  obtain ⟨x,hxs,hfx,_,_⟩:=hCW.exists_fixedPoint' hcomp hs_maps h0s hed
  have hCF:C.mulVec (F x)=0:=by
    have hfx' : x-C.mulVec (F x)=x:=hfx
    exact sub_eq_self.mp hfx'
  have hlin_half : ∀ i:Fin m,∑ j:Fin m,|(1-C*J₀) i j| ≤ 1/2:=fun i=>by
    linarith [h_contr i,hrem_nn i]
  have hCJ:IsUnit (C*J₀):=by
    refine q1 fun v hv=>?_
    have hvEq:v=(1-C*J₀).mulVec v:=by
      simp [Matrix.sub_mulVec,hv]
    have hnorm : ‖v‖ ≤ (1/2:ℝ)*‖v‖:=by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      conv_lhs=>rw [hvEq]
      simp only [Matrix.mulVec,dotProduct]
      calc
        |∑ j:Fin m,(1-C*J₀) i j*v j|
          ≤ ∑ j:Fin m,|(1-C*J₀) i j| * |v j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>?_)
            rw [abs_mul]
        _ ≤ ∑ j:Fin m,|(1-C*J₀) i j| * ‖v‖:=by
            refine Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
        _=(∑ j:Fin m,|(1-C*J₀) i j|)*‖v‖:=by rw [← Finset.sum_mul]
        _ ≤ (1/2:ℝ)*‖v‖:=mul_le_mul_of_nonneg_right (hlin_half i) (norm_nonneg _)
    have hnorm0 : ‖v‖=0:=by linarith [norm_nonneg v]
    exact norm_eq_zero.mp hnorm0
  have hC:IsUnit C:=by
    rw [Matrix.isUnit_iff_isUnit_det] at hCJ ⊢
    rw [Matrix.det_mul] at hCJ
    exact isUnit_of_mul_isUnit_left hCJ
  refine ⟨x,hxs,?_⟩
  have hCdet:IsUnit C.det:=(Matrix.isUnit_iff_isUnit_det C).mp hC
  calc
    F x=(1:Matrix (Fin m) (Fin m) ℝ).mulVec (F x):=by simp
    _=(C⁻¹*C).mulVec (F x):=by rw [Matrix.nonsing_inv_mul C hCdet]
    _=C⁻¹.mulVec (C.mulVec (F x)):=by rw [Matrix.mulVec_mulVec]
    _=0:=by rw [hCF,Matrix.mulVec_zero]
end Banach
section JetEngine
def q14 (a b:Nat):Nat:=(a+b-1)/b
lemma q15 (a:Nat) {b:Nat} (hb:0 < b):a ≤ q14 a b*b:=by
  simp only [q14]
  have h1:=Nat.div_add_mod (a+b-1) b
  have h2:=Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm] at h1
  omega
lemma q16 (a:Nat) {b:Nat} (hb:0 < b):(a:ℝ)/(b:ℝ) ≤ (q14 a b:ℝ):=by
  have hbR:(0:ℝ) < (b:ℝ):=Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  exact_mod_cast q15 a hb
lemma q17 (a:Int) {S:Nat} (hS:0 < S) :
    |((a/(S:Int):Int):ℝ)-(a:ℝ)/(S:ℝ)| ≤ 1:=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hSZ:(S:Int) ≠ 0:=by omega
  have h0:=Int.ediv_mul_add_emod a (S:Int)
  have hnn:=Int.emod_nonneg a hSZ
  have hlt:=Int.emod_lt_of_pos a (by omega:(0:Int) < S)
  have hR:((a/(S:Int):Int):ℝ)*(S:ℝ)+((a % (S:Int):Int):ℝ)=(a:ℝ):=by
    have hR0:((a/(S:Int):Int):ℝ)*((S:Int):ℝ)+((a % (S:Int):Int):ℝ)=(a:ℝ):=by
      exact_mod_cast h0
    simpa using hR0
  have hdiff:((a/(S:Int):Int):ℝ)-(a:ℝ)/(S:ℝ) =
      -((a % (S:Int):Int):ℝ)/(S:ℝ):=by
    field_simp [hSR.ne']
    linarith
  rw [hdiff,abs_div,abs_neg,abs_of_pos hSR,div_le_one hSR]
  have h1:(0:ℝ) ≤ ((a % (S:Int):Int):ℝ):=by exact_mod_cast hnn
  have h2:((a % (S:Int):Int):ℝ) ≤ (S:ℝ):=by
    have h2' : ((a % (S:Int):Int):ℝ) ≤ ((S:Int):ℝ):=by exact_mod_cast le_of_lt hlt
    simpa using h2'
  rwa [abs_of_nonneg h1]
lemma q18 (a:Int) {S:Nat} (hS:0 < S) :
    |((a/(S:Int):Int):ℝ)/(S:ℝ)-(a:ℝ)/((S:ℝ) ^ 2)| ≤ 1/(S:ℝ):=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hEq:((a/(S:Int):Int):ℝ)/(S:ℝ)-(a:ℝ)/((S:ℝ) ^ 2) =
      (((a/(S:Int):Int):ℝ)-(a:ℝ)/(S:ℝ))/(S:ℝ):=by
    field_simp [hSR.ne']
  rw [hEq,abs_div,abs_of_pos hSR]
  exact div_le_div_of_nonneg_right (q17 a hS) hSR.le
structure Jet where
  val  : Int
  dval:Int
  verr:Nat
  grad:List Int
  lip  : Nat
  rem  : Nat
  deriving Repr,DecidableEq,Inhabited
def q19 (cInt:Int) (n:Nat):Jet :=
  ⟨cInt,0,0,List.replicate n 0,0,0⟩
def q20 (emInt:Int) (n S:Nat):Jet :=
  ⟨emInt,(S:Int),0,List.replicate n 0,0,0⟩
def jVar (idx:Nat) (xmInt vInt:Int) (n S:Nat):Jet :=
  ⟨xmInt,vInt,0,List.ofFn (fun i:Fin n=>if (i:Nat)=idx then (S:Int) else 0),S,0⟩
def jAdd (a b:Jet):Jet :=
  ⟨a.val+b.val,a.dval+b.dval,a.verr+b.verr,
    List.zipWith (·+·) a.grad b.grad,a.lip+b.lip,a.rem+b.rem⟩
def jSub (a b:Jet):Jet :=
  ⟨a.val-b.val,a.dval-b.dval,a.verr+b.verr,
    List.zipWith (· - ·) a.grad b.grad,a.lip+b.lip,a.rem+b.rem⟩
def q21 (k:Int) (a:Jet):Jet :=
  let ak:=k.natAbs
  ⟨k*a.val,k*a.dval,ak*a.verr,a.grad.map (fun g=>k*g),ak*a.lip,ak*a.rem⟩
def jMul (a b:Jet) (S hInt RInt:Nat):Jet :=
  let qVal:=(a.val*b.val)/(S:Int)
  let qDval:=(a.val*b.dval+b.val*a.dval)/(S:Int)
  let A0max:=a.val.natAbs+q14 (a.dval.natAbs*hInt) S
  let B0max:=b.val.natAbs+q14 (b.dval.natAbs*hInt) S
  let verr:=q14 (A0max*b.verr+B0max*a.verr+a.verr*b.verr) S +
              q14 (a.dval.natAbs*b.dval.natAbs*hInt*hInt) (S*S*S) +
              1+q14 hInt S
  let Da:=q14 (a.dval.natAbs*hInt) S+a.verr+q14 (a.lip*RInt) S
  let Db:=q14 (b.dval.natAbs*hInt) S+b.verr+q14 (b.lip*RInt) S
  let Ma:=a.val.natAbs+Da
  let Mb:=b.val.natAbs+Db
  let lip:=q14 (Ma*b.lip+Mb*a.lip) S
  let n:=a.grad.length
  let grad:=List.zipWith (fun ga gb=>(a.val*gb+b.val*ga)/(S:Int)) a.grad b.grad
  let rem:=q14 (Da*b.lip+Db*a.lip) S +
             q14 (a.val.natAbs*b.rem+b.val.natAbs*a.rem) S+n
  ⟨qVal,qDval,verr,grad,lip,rem⟩
def q22:List Int→List Int→Int
  | x :: xs,y :: ys=>x*y+q22 xs ys
  | _,_=>0
def q23 (cs:List Int) (vs:List Nat):Nat :=
  match cs,vs with
  | c :: cs',v :: vs'=>c.natAbs*v+q23 cs' vs'
  | _,_=>0
def q24 (n S Sc hInt RInt i:Nat) (crow:List Int) (jets:List Jet):Bool :=
  let dv0:=(q22 crow (jets.map (·.val))).natAbs
  let dv1:=q14 ((q22 crow (jets.map (·.dval))).natAbs*hInt) S
  let de:=q23 crow (jets.map (·.verr))
  let dispOk:=decide (2*(dv0+dv1+de) ≤ Sc*RInt)
  let rowE0:=(List.range n).foldl (fun acc k =>
    let cj:=q22 crow (jets.map (fun jt=>jt.grad.getD k 0))
    let target:Int:=if k=i then (Sc*S:Nat) else 0
    acc+(target-cj).natAbs) 0
  let rowRem:=q23 crow (jets.map (·.rem))
  let contrOk:=decide (2*(rowE0+rowRem) ≤ Sc*S)
  dispOk && contrOk
def q25 (n S Sc hInt RInt:Nat) (C:List (List Int)) (jets:List Jet):Bool :=
  decide (0 < RInt) && decide (0 < S) && decide (0 < Sc) &&
  decide (C.length=n) && decide (jets.length=n) &&
  (jets.all (fun jt=>decide (jt.grad.length=n))) &&
  ((List.range n).all (fun i =>
    q24 n S Sc hInt RInt i (C.getD i []) jets))
structure q56 {m:ℕ} (S hInt RInt:Nat) (j:Jet) (f:ℝ→(Fin m→ℝ)→ℝ):Prop where
  grad_len:j.grad.length=m
  val_bound : ∀ δ : ℝ,|δ| ≤ (hInt:ℝ)/(S:ℝ) →
    |f δ 0-((j.val:ℝ)+(j.dval:ℝ)*δ)/(S:ℝ)| ≤ (j.verr:ℝ)/(S:ℝ)
  lip_bound : ∀ δ : ℝ,|δ| ≤ (hInt:ℝ)/(S:ℝ) →
    ∀ u₁ ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ)),
    ∀ u₂ ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ)),
    |f δ u₁ - f δ u₂| ≤ ((j.lip:ℝ)/(S:ℝ))*dist u₁ u₂
  rem_bound : ∀ δ : ℝ,|δ| ≤ (hInt:ℝ)/(S:ℝ) →
    ∀ u₁ ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ)),
    ∀ u₂ ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ)),
    |f δ u₁ - f δ u₂ - ∑ k:Fin m,((j.grad.getD k 0:ℝ)/(S:ℝ))*(u₁ k-u₂ k)| ≤
      ((j.rem:ℝ)/(S:ℝ))*dist u₁ u₂
lemma q26 {m:ℕ} {S hInt RInt:Nat} (cInt:Int) :
    q56 (m:=m) S hInt RInt (q19 cInt m) (fun _ _=>(cInt:ℝ)/(S:ℝ)) where
  grad_len:=by simp [q19]
  val_bound δ _:=by simp [q19]
  lip_bound δ _ u₁ _ u₂ _:=by simp [q19]
  rem_bound δ _ u₁ _ u₂ _:=by simp [q19]
lemma q27 {m:ℕ} {S hInt RInt:Nat} (hS:0 < S) (emInt:Int) :
    q56 (m:=m) S hInt RInt (q20 emInt m S) (fun δ _=>(emInt:ℝ)/(S:ℝ)+δ) where
  grad_len:=by simp [q20]
  val_bound δ _:=by
    have hSR:(S:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hS.ne'
    have hEq:(emInt:ℝ)/(S:ℝ)+δ - ((emInt:ℝ)+(S:ℝ)*δ)/(S:ℝ)=0:=by
      field_simp [hSR];ring
    simp [q20,hEq]
  lip_bound δ _ u₁ _ u₂ _:=by simp [q20]
  rem_bound δ _ u₁ _ u₂ _:=by simp [q20]
lemma q28 {m:ℕ} {S hInt RInt:Nat} (hS:0 < S) (idx:Fin m) (xmInt vInt:Int) :
    q56 (m:=m) S hInt RInt (jVar idx xmInt vInt m S)
      (fun δ u=>((xmInt:ℝ)+(vInt:ℝ)*δ)/(S:ℝ)+u idx) where
  grad_len:=by simp [jVar]
  val_bound δ _:=by simp [jVar]
  lip_bound δ _ u₁ _ u₂ _:=by
    simp only [jVar]
    have hEq:(((xmInt:ℝ)+(vInt:ℝ)*δ)/(S:ℝ)+u₁ idx) -
        (((xmInt:ℝ)+(vInt:ℝ)*δ)/(S:ℝ)+u₂ idx)=(u₁ - u₂) idx:=by
      simp [Pi.sub_apply]
    rw [hEq,div_self (Nat.cast_ne_zero.mpr hS.ne'),one_mul,dist_eq_norm]
    exact norm_le_pi_norm (u₁ - u₂) idx
  rem_bound δ _ u₁ _ u₂ _:=by
    simp only [jVar]
    have hsum:(∑ k:Fin m,((((List.ofFn fun i:Fin m=>if (i:Nat)=↑idx then (S:Int) else 0).getD (↑k) 0:Int):ℝ)/(S:ℝ))*(u₁ k-u₂ k))=u₁ idx-u₂ idx:=by
      rw [Finset.sum_eq_single idx]
      · simp [Nat.cast_ne_zero.mpr hS.ne']
      · intro k _ hki
        have hk:(k:Nat) ≠ (idx:Nat):=fun h=>hki (Fin.ext h)
        simp [hk]
      · intro hi;exact absurd (Finset.mem_univ idx) hi
    have hEq:(((xmInt:ℝ)+(vInt:ℝ)*δ)/(S:ℝ)+u₁ idx) -
        (((xmInt:ℝ)+(vInt:ℝ)*δ)/(S:ℝ)+u₂ idx) -
        (u₁ idx-u₂ idx)=0:=by ring
    rw [hsum,hEq,abs_zero]
    positivity
lemma q29 {a b:List Int} (k:Nat) (hk:k < a.length) (hkl:k < b.length) :
    (List.zipWith (·+·) a b).getD k 0=a.getD k 0+b.getD k 0:=by
  simp [List.getD_eq_getElem?_getD,hk,hkl]
lemma q30 {a b:List Int} (k:Nat) (hk:k < a.length) (hkl:k < b.length) :
    (List.zipWith (· - ·) a b).getD k 0=a.getD k 0-b.getD k 0:=by
  simp [List.getD_eq_getElem?_getD,hk,hkl]
lemma q31 {m S hInt RInt:Nat} {a b:Jet} {fa fb:ℝ→(Fin m→ℝ)→ℝ}
    (ha:q56 S hInt RInt a fa) (hb:q56 S hInt RInt b fb) :
    q56 S hInt RInt (jAdd a b) (fun δ u=>fa δ u+fb δ u) where
  grad_len:=by simp [jAdd,ha.grad_len,hb.grad_len]
  val_bound δ hδ:=by
    simp only [jAdd,Int.cast_add,Nat.cast_add]
    calc
      |fa δ 0+fb δ 0-(↑a.val+↑b.val+(↑a.dval+↑b.dval)*δ)/↑S|
        = |(fa δ 0-(↑a.val+↑a.dval*δ)/↑S)+(fb δ 0-(↑b.val+↑b.dval*δ)/↑S)| := by congr 1;ring
      _ ≤ |fa δ 0-(↑a.val+↑a.dval*δ)/↑S| + |fb δ 0-(↑b.val+↑b.dval*δ)/↑S| := abs_add_le _ _
      _ ≤ ↑a.verr/↑S+↑b.verr/↑S:=add_le_add (ha.val_bound δ hδ) (hb.val_bound δ hδ)
      _=(↑a.verr+↑b.verr)/↑S:=by ring
  lip_bound δ hδ u₁ hu₁ u₂ hu₂:=by
    simp only [jAdd,Nat.cast_add]
    calc
      |fa δ u₁+fb δ u₁ - (fa δ u₂+fb δ u₂)|
        = |(fa δ u₁ - fa δ u₂)+(fb δ u₁ - fb δ u₂)| := by congr 1;ring
      _ ≤ |fa δ u₁ - fa δ u₂| + |fb δ u₁ - fb δ u₂| := abs_add_le _ _
      _ ≤ (↑a.lip/↑S)*dist u₁ u₂+(↑b.lip/↑S)*dist u₁ u₂ :=
          add_le_add (ha.lip_bound δ hδ u₁ hu₁ u₂ hu₂) (hb.lip_bound δ hδ u₁ hu₁ u₂ hu₂)
      _=((↑a.lip+↑b.lip)/↑S)*dist u₁ u₂:=by ring
  rem_bound δ hδ u₁ hu₁ u₂ hu₂:=by
    simp only [jAdd,Nat.cast_add]
    have hsum:(∑ k:Fin m,((((List.zipWith (·+·) a.grad b.grad).getD (↑k) 0:Int):ℝ)/↑S)*(u₁ k-u₂ k)) =
        (∑ k:Fin m,((a.grad.getD (↑k) 0:ℝ)/↑S)*(u₁ k-u₂ k)) +
        (∑ k:Fin m,((b.grad.getD (↑k) 0:ℝ)/↑S)*(u₁ k-u₂ k)):=by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _=>?_
      rw [q29 k (ha.grad_len ▸ k.isLt) (hb.grad_len ▸ k.isLt)]
      push_cast;ring
    rw [hsum]
    calc
      |fa δ u₁+fb δ u₁ - (fa δ u₂+fb δ u₂) -
          ((∑ k:Fin m,(↑(a.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)) +
           (∑ k:Fin m,(↑(b.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)))|
        = |(fa δ u₁ - fa δ u₂ - ∑ k:Fin m,(↑(a.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)) +
           (fb δ u₁ - fb δ u₂ - ∑ k:Fin m,(↑(b.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k))| := by congr 1;ring
      _ ≤ |fa δ u₁ - fa δ u₂ - ∑ k:Fin m,(↑(a.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)| +
           |fb δ u₁ - fb δ u₂ - ∑ k:Fin m,(↑(b.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)| := abs_add_le _ _
      _ ≤ (↑a.rem/↑S)*dist u₁ u₂+(↑b.rem/↑S)*dist u₁ u₂ :=
          add_le_add (ha.rem_bound δ hδ u₁ hu₁ u₂ hu₂) (hb.rem_bound δ hδ u₁ hu₁ u₂ hu₂)
      _=((↑a.rem+↑b.rem)/↑S)*dist u₁ u₂:=by ring
lemma q32 {m S hInt RInt:Nat} {a b:Jet} {fa fb:ℝ→(Fin m→ℝ)→ℝ}
    (ha:q56 S hInt RInt a fa) (hb:q56 S hInt RInt b fb) :
    q56 S hInt RInt (jSub a b) (fun δ u=>fa δ u-fb δ u) where
  grad_len:=by simp [jSub,ha.grad_len,hb.grad_len]
  val_bound δ hδ:=by
    simp only [jSub,Int.cast_sub,Nat.cast_add]
    calc
      |fa δ 0-fb δ 0-(↑a.val-↑b.val+(↑a.dval-↑b.dval)*δ)/↑S|
        = |(fa δ 0-(↑a.val+↑a.dval*δ)/↑S)-(fb δ 0-(↑b.val+↑b.dval*δ)/↑S)| := by congr 1;ring
      _ ≤ |fa δ 0-(↑a.val+↑a.dval*δ)/↑S| + |fb δ 0-(↑b.val+↑b.dval*δ)/↑S| := abs_sub _ _
      _ ≤ ↑a.verr/↑S+↑b.verr/↑S:=add_le_add (ha.val_bound δ hδ) (hb.val_bound δ hδ)
      _=(↑a.verr+↑b.verr)/↑S:=by ring
  lip_bound δ hδ u₁ hu₁ u₂ hu₂:=by
    simp only [jSub,Nat.cast_add]
    calc
      |fa δ u₁ - fb δ u₁ - (fa δ u₂ - fb δ u₂)|
        = |(fa δ u₁ - fa δ u₂)-(fb δ u₁ - fb δ u₂)| := by congr 1;ring
      _ ≤ |fa δ u₁ - fa δ u₂| + |fb δ u₁ - fb δ u₂| := abs_sub _ _
      _ ≤ (↑a.lip/↑S)*dist u₁ u₂+(↑b.lip/↑S)*dist u₁ u₂ :=
          add_le_add (ha.lip_bound δ hδ u₁ hu₁ u₂ hu₂) (hb.lip_bound δ hδ u₁ hu₁ u₂ hu₂)
      _=((↑a.lip+↑b.lip)/↑S)*dist u₁ u₂:=by ring
  rem_bound δ hδ u₁ hu₁ u₂ hu₂:=by
    simp only [jSub,Nat.cast_add]
    have hsum:(∑ k:Fin m,((((List.zipWith (· - ·) a.grad b.grad).getD (↑k) 0:Int):ℝ)/↑S)*(u₁ k-u₂ k)) =
        (∑ k:Fin m,((a.grad.getD (↑k) 0:ℝ)/↑S)*(u₁ k-u₂ k)) -
        (∑ k:Fin m,((b.grad.getD (↑k) 0:ℝ)/↑S)*(u₁ k-u₂ k)):=by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _=>?_
      rw [q30 k (ha.grad_len ▸ k.isLt) (hb.grad_len ▸ k.isLt)]
      push_cast;ring
    rw [hsum]
    calc
      |fa δ u₁ - fb δ u₁ - (fa δ u₂ - fb δ u₂) -
          ((∑ k:Fin m,(↑(a.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)) -
           (∑ k:Fin m,(↑(b.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)))|
        = |(fa δ u₁ - fa δ u₂ - ∑ k:Fin m,(↑(a.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)) -
           (fb δ u₁ - fb δ u₂ - ∑ k:Fin m,(↑(b.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k))| := by congr 1;ring
      _ ≤ |fa δ u₁ - fa δ u₂ - ∑ k:Fin m,(↑(a.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)| +
           |fb δ u₁ - fb δ u₂ - ∑ k:Fin m,(↑(b.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)| := abs_sub _ _
      _ ≤ (↑a.rem/↑S)*dist u₁ u₂+(↑b.rem/↑S)*dist u₁ u₂ :=
          add_le_add (ha.rem_bound δ hδ u₁ hu₁ u₂ hu₂) (hb.rem_bound δ hδ u₁ hu₁ u₂ hu₂)
      _=((↑a.rem+↑b.rem)/↑S)*dist u₁ u₂:=by ring
lemma q33 {m S hInt RInt:Nat} (c:Int) {a:Jet} {fa:ℝ→(Fin m→ℝ)→ℝ}
    (ha:q56 S hInt RInt a fa) :
    q56 S hInt RInt (q21 c a) (fun δ u=>(c:ℝ)*fa δ u) where
  grad_len:=by simp [q21,ha.grad_len]
  val_bound δ hδ:=by
    simp only [q21,Int.cast_mul,Nat.cast_mul,q0]
    calc
      |↑c*fa δ 0-(↑c*↑a.val+↑c*↑a.dval*δ)/↑S|
        = |↑c| * |fa δ 0-(↑a.val+↑a.dval*δ)/↑S| := by rw [← abs_mul];congr 1;ring
      _ ≤ |↑c| * (↑a.verr/↑S):=mul_le_mul_of_nonneg_left (ha.val_bound δ hδ) (abs_nonneg _)
      _ = |↑c| * ↑a.verr/↑S:=by ring
  lip_bound δ hδ u₁ hu₁ u₂ hu₂:=by
    simp only [q21,Nat.cast_mul,q0]
    calc
      |↑c*fa δ u₁ - ↑c*fa δ u₂|
        = |↑c| * |fa δ u₁ - fa δ u₂| := by rw [← abs_mul];congr 1;ring
      _ ≤ |↑c| * ((↑a.lip/↑S)*dist u₁ u₂) :=
          mul_le_mul_of_nonneg_left (ha.lip_bound δ hδ u₁ hu₁ u₂ hu₂) (abs_nonneg _)
      _ = |↑c| * ↑a.lip/↑S*dist u₁ u₂:=by ring
  rem_bound δ hδ u₁ hu₁ u₂ hu₂:=by
    simp only [q21,Nat.cast_mul,q0]
    have hsum:(∑ k:Fin m,((((a.grad.map (fun g=>c*g)).getD (↑k) 0:Int):ℝ)/↑S)*(u₁ k-u₂ k)) =
        (c:ℝ)*∑ k:Fin m,((a.grad.getD (↑k) 0:ℝ)/↑S)*(u₁ k-u₂ k):=by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _=>?_
      have hk:(k:Nat) < a.grad.length:=ha.grad_len ▸ k.isLt
      simp [List.getD_eq_getElem?_getD,hk]
      ring
    rw [hsum]
    calc
      |↑c*fa δ u₁ - ↑c*fa δ u₂ - ↑c*∑ k:Fin m,(↑(a.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)|
        = |↑c| * |fa δ u₁ - fa δ u₂ - ∑ k:Fin m,(↑(a.grad.getD (↑k) 0)/↑S)*(u₁ k-u₂ k)| := by
          rw [← abs_mul];congr 1;ring
      _ ≤ |↑c| * ((↑a.rem/↑S)*dist u₁ u₂) :=
          mul_le_mul_of_nonneg_left (ha.rem_bound δ hδ u₁ hu₁ u₂ hu₂) (abs_nonneg _)
      _ = |↑c| * ↑a.rem/↑S*dist u₁ u₂:=by ring
lemma q34 {m S hInt RInt:Nat} (hS:0 < S) {a:Jet} {fa:ℝ→(Fin m→ℝ)→ℝ}
    (ha:q56 S hInt RInt a fa) {δ : ℝ} (hδ : |δ| ≤ (hInt:ℝ)/(S:ℝ))
    {u:Fin m→ℝ} (hu:u ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ))) :
    |fa δ u-(a.val:ℝ)/(S:ℝ)| ≤
      ((q14 (a.dval.natAbs*hInt) S+a.verr+q14 (a.lip*RInt) S:Nat):ℝ)/(S:ℝ):=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have h0in:(0:Fin m→ℝ) ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ)):=by
    simp [div_nonneg]
  have hdist:dist u 0 ≤ (RInt:ℝ)/(S:ℝ):=by simpa using hu
  have h1 : |fa δ u-fa δ 0| ≤ ((a.lip:ℝ)/S)*(RInt/S) :=
    (ha.lip_bound δ hδ u hu 0 h0in).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have h1' : |fa δ u-fa δ 0| ≤ (q14 (a.lip*RInt) S:ℝ)/S:=by
    refine h1.trans ?_
    have hc:=q16 (a.lip*RInt) hS
    rw [show (a.lip:ℝ)/S*(RInt/S)=((↑(a.lip*RInt):ℝ)/S)/S by push_cast;ring]
    exact div_le_div_of_nonneg_right hc hSR.le
  have h2:=ha.val_bound δ hδ
  have h3 : |(a.dval:ℝ)*δ / S| ≤ (q14 (a.dval.natAbs*hInt) S:ℝ)/S:=by
    rw [abs_div,abs_of_pos hSR,div_le_div_iff_of_pos_right hSR,abs_mul]
    calc
      |(a.dval:ℝ)| * |δ| ≤ (a.dval.natAbs:ℝ)*(hInt/S):=by
        rw [q0]
        exact mul_le_mul_of_nonneg_left hδ (by positivity)
      _=(↑(a.dval.natAbs*hInt):ℝ)/S:=by push_cast;ring
      _ ≤ (q14 (a.dval.natAbs*hInt) S:ℝ):=q16 _ hS
  have hEq:fa δ u-(a.val:ℝ)/S =
      (fa δ u-fa δ 0)+(fa δ 0-((a.val:ℝ)+a.dval*δ)/S)+(a.dval*δ / S):=by ring
  rw [hEq]
  have htri : |(fa δ u-fa δ 0)+(fa δ 0-((a.val:ℝ)+a.dval*δ)/S)+(a.dval*δ / S)| ≤
      |fa δ u-fa δ 0| + |fa δ 0-((a.val:ℝ)+a.dval*δ)/S| + |a.dval*δ / S| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hRhs:(q14 (a.dval.natAbs*hInt) S:ℝ)/S+(a.verr:ℝ)/S+(q14 (a.lip*RInt) S:ℝ)/S =
      ((q14 (a.dval.natAbs*hInt) S+a.verr+q14 (a.lip*RInt) S:Nat):ℝ)/S:=by
    push_cast;ring
  linarith [htri,h1',h2,h3,hRhs]
lemma q35 {m S hInt RInt:Nat} (hS:0 < S) {a:Jet} {fa:ℝ→(Fin m→ℝ)→ℝ}
    (ha:q56 S hInt RInt a fa) {δ : ℝ} (hδ : |δ| ≤ (hInt:ℝ)/(S:ℝ))
    {u:Fin m→ℝ} (hu:u ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ))) :
    |fa δ u| ≤ ((a.val.natAbs+q14 (a.dval.natAbs*hInt) S+a.verr+q14 (a.lip*RInt) S:Nat):ℝ)/(S:ℝ):=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hsub:=q34 hS ha hδ hu
  have hval : |(a.val:ℝ)/S| = (a.val.natAbs:ℝ)/S:=by
    rw [abs_div,abs_of_pos hSR,q0]
  have hEq:fa δ u=(a.val:ℝ)/S+(fa δ u-(a.val:ℝ)/S):=by ring
  rw [hEq]
  have htri:=abs_add_le ((a.val:ℝ)/S) (fa δ u-(a.val:ℝ)/S)
  push_cast
  push_cast at hsub
  simp only [add_div] at hsub ⊢
  linarith
lemma q36 {m S hInt RInt:Nat} (hS:0 < S) {a b:Jet} {fa fb:ℝ→(Fin m→ℝ)→ℝ}
    (ha:q56 S hInt RInt a fa) (hb:q56 S hInt RInt b fb) :
    q56 S hInt RInt (jMul a b S hInt RInt) (fun δ u=>fa δ u*fb δ u) where
  grad_len:=by simp [jMul,ha.grad_len,hb.grad_len]
  val_bound δ hδ:=by
    have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
    set A0:ℝ:=((a.val:ℝ)+a.dval*δ)/S
    set B0:ℝ:=((b.val:ℝ)+b.dval*δ)/S
    set A0m:Nat:=a.val.natAbs+q14 (a.dval.natAbs*hInt) S
    set B0m:Nat:=b.val.natAbs+q14 (b.dval.natAbs*hInt) S
    have hA0 : |A0| ≤ (A0m:ℝ)/S:=by
      rw [show A0=(a.val:ℝ)/S+(a.dval*δ)/S by ring]
      refine (abs_add_le _ _).trans ?_
      have hv1 : |(a.val:ℝ)/S| = (a.val.natAbs:ℝ)/S:=by
        rw [abs_div,abs_of_pos hSR,q0]
      have hv2 : |(a.dval:ℝ)*δ / S| ≤ (q14 (a.dval.natAbs*hInt) S:ℝ)/S:=by
        rw [abs_div,abs_of_pos hSR,div_le_div_iff_of_pos_right hSR,abs_mul]
        calc
          |(a.dval:ℝ)| * |δ| ≤ (a.dval.natAbs:ℝ)*(hInt/S):=by
            rw [q0];exact mul_le_mul_of_nonneg_left hδ (by positivity)
          _=(↑(a.dval.natAbs*hInt):ℝ)/S:=by push_cast;ring
          _ ≤ (q14 (a.dval.natAbs*hInt) S:ℝ):=q16 _ hS
      rw [hv1]
      push_cast [A0m]
      rw [add_div]
      linarith
    have hB0 : |B0| ≤ (B0m:ℝ)/S:=by
      rw [show B0=(b.val:ℝ)/S+(b.dval*δ)/S by ring]
      refine (abs_add_le _ _).trans ?_
      have hv1 : |(b.val:ℝ)/S| = (b.val.natAbs:ℝ)/S:=by
        rw [abs_div,abs_of_pos hSR,q0]
      have hv2 : |(b.dval:ℝ)*δ / S| ≤ (q14 (b.dval.natAbs*hInt) S:ℝ)/S:=by
        rw [abs_div,abs_of_pos hSR,div_le_div_iff_of_pos_right hSR,abs_mul]
        calc
          |(b.dval:ℝ)| * |δ| ≤ (b.dval.natAbs:ℝ)*(hInt/S):=by
            rw [q0];exact mul_le_mul_of_nonneg_left hδ (by positivity)
          _=(↑(b.dval.natAbs*hInt):ℝ)/S:=by push_cast;ring
          _ ≤ (q14 (b.dval.natAbs*hInt) S:ℝ):=q16 _ hS
      rw [hv1]
      push_cast [B0m]
      rw [add_div]
      linarith
    have hea:=ha.val_bound δ hδ
    have heb:=hb.val_bound δ hδ
    have h1 : |fa δ 0*fb δ 0-A0*B0| ≤
        (q14 (A0m*b.verr+B0m*a.verr+a.verr*b.verr) S:ℝ)/S:=by
      have hid:fa δ 0*fb δ 0-A0*B0 =
          A0*(fb δ 0-B0)+B0*(fa δ 0-A0)+(fa δ 0-A0)*(fb δ 0-B0):=by ring
      rw [hid]
      have htri : |A0*(fb δ 0-B0)+B0*(fa δ 0-A0)+(fa δ 0-A0)*(fb δ 0-B0)| ≤
          |A0| * |fb δ 0-B0| + |B0| * |fa δ 0-A0| + |fa δ 0-A0| * |fb δ 0-B0| := by
        calc
          _ ≤ |A0*(fb δ 0-B0)+B0*(fa δ 0-A0)| + |(fa δ 0-A0)*(fb δ 0-B0)| := abs_add_le _ _
          _ ≤ (|A0*(fb δ 0-B0)| + |B0*(fa δ 0-A0)|) + |(fa δ 0-A0)*(fb δ 0-B0)| :=
              add_le_add (abs_add_le _ _) le_rfl
          _=_:=by simp [abs_mul]
      refine htri.trans ?_
      have hp1 : |A0| * |fb δ 0-B0| ≤ ((A0m:ℝ)/S)*((b.verr:ℝ)/S) :=
        mul_le_mul hA0 heb (abs_nonneg _) (by positivity)
      have hp2 : |B0| * |fa δ 0-A0| ≤ ((B0m:ℝ)/S)*((a.verr:ℝ)/S) :=
        mul_le_mul hB0 hea (abs_nonneg _) (by positivity)
      have hp3 : |fa δ 0-A0| * |fb δ 0-B0| ≤ ((a.verr:ℝ)/S)*((b.verr:ℝ)/S) :=
        mul_le_mul hea heb (abs_nonneg _) (by positivity)
      calc
        |A0| * |fb δ 0-B0| + |B0| * |fa δ 0-A0| + |fa δ 0-A0| * |fb δ 0-B0|
          ≤ ((A0m*b.verr+B0m*a.verr+a.verr*b.verr:Nat):ℝ)/S/S:=by
            push_cast
            linarith [show ((A0m:ℝ)/S)*(b.verr/S)+((B0m:ℝ)/S)*(a.verr/S) +
              (a.verr/S)*(b.verr/S)=((A0m:ℝ)*b.verr+B0m*a.verr+a.verr*b.verr)/S/S by ring]
        _ ≤ (q14 (A0m*b.verr+B0m*a.verr+a.verr*b.verr) S:ℝ)/S :=
            div_le_div_of_nonneg_right (q16 _ hS) hSR.le
    have hq1 : |((a.val*b.val:Int):ℝ)/S^2-(((a.val*b.val)/(S:Int):Int):ℝ)/S| ≤ 1/S:=by
      rw [abs_sub_comm];exact q18 (a.val*b.val) hS
    have hq2 : |((((a.val*b.dval+b.val*a.dval:Int):ℝ)/S^2 -
        (((a.val*b.dval+b.val*a.dval)/(S:Int):Int):ℝ)/S)*δ)| ≤ (q14 hInt S:ℝ)/S:=by
      rw [abs_mul,abs_sub_comm]
      calc
        _ ≤ (1/(S:ℝ))*(hInt/S) :=
            mul_le_mul (q18 _ hS) hδ (abs_nonneg _) (by positivity)
        _=((hInt:ℝ)/S)/S:=by ring
        _ ≤ (q14 hInt S:ℝ)/S:=div_le_div_of_nonneg_right (q16 hInt hS) hSR.le
    have hq3 : |(((a.dval:ℝ)*b.dval/S^2)*δ^2)| ≤
        (q14 (a.dval.natAbs*b.dval.natAbs*hInt*hInt) (S*S*S):ℝ)/S:=by
      rw [abs_mul,abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hSR]
      have hS3:0 < S*S*S:=Nat.mul_pos (Nat.mul_pos hS hS) hS
      calc
        |(a.dval:ℝ)| * |↑b.dval| / (S:ℝ)^2 * |δ|^2
          ≤ ((a.dval.natAbs:ℝ)*b.dval.natAbs/S^2)*(hInt/S)^2:=by
            rw [q0 a.dval,q0 b.dval]
            refine mul_le_mul (le_refl _) ?_ (sq_nonneg _) (by positivity)
            exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
        _=(↑(a.dval.natAbs*b.dval.natAbs*hInt*hInt):ℝ)/↑(S*S*S)/S:=by
            push_cast;ring
        _ ≤ (q14 (a.dval.natAbs*b.dval.natAbs*hInt*hInt) (S*S*S):ℝ)/S :=
            div_le_div_of_nonneg_right (q16 _ hS3) hSR.le
    simp only [jMul]
    have hsplit : |A0*B0-(((a.val*b.val)/(S:Int):Int)+((a.val*b.dval+b.val*a.dval)/(S:Int):Int)*δ)/S| ≤
        (1/(S:ℝ))+(q14 hInt S:ℝ)/S+(q14 (a.dval.natAbs*b.dval.natAbs*hInt*hInt) (S*S*S):ℝ)/S:=by
      have hEq:A0*B0-(↑((a.val*b.val)/↑S)+↑((a.val*b.dval+b.val*a.dval)/↑S)*δ)/↑S =
          (((a.val*b.val:Int):ℝ)/S^2-(((a.val*b.val)/(S:Int):Int):ℝ)/S) +
          ((((a.val*b.dval+b.val*a.dval:Int):ℝ)/S^2-(((a.val*b.dval+b.val*a.dval)/(S:Int):Int):ℝ)/S)*δ) +
          (((a.dval:ℝ)*b.dval/S^2)*δ^2):=by
        push_cast;simp only [A0,B0];ring
      rw [hEq]
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      linarith [hq1,hq2,hq3]
    have hfinal:fa δ 0*fb δ 0-(↑((a.val*b.val)/↑S)+↑((a.val*b.dval+b.val*a.dval)/↑S)*δ)/↑S =
        (fa δ 0*fb δ 0-A0*B0) +
        (A0*B0-(↑((a.val*b.val)/↑S)+↑((a.val*b.dval+b.val*a.dval)/↑S)*δ)/↑S):=by ring
    rw [hfinal]
    refine (abs_add_le _ _).trans ?_
    dsimp only [A0m,B0m] at h1
    rw [show ((q14 ((a.val.natAbs+q14 (a.dval.natAbs*hInt) S)*b.verr +
        (b.val.natAbs+q14 (b.dval.natAbs*hInt) S)*a.verr+a.verr*b.verr) S +
        q14 (a.dval.natAbs*b.dval.natAbs*hInt*hInt) (S*S*S)+1+q14 hInt S:Nat):ℝ)/(S:ℝ) =
        (q14 ((a.val.natAbs+q14 (a.dval.natAbs*hInt) S)*b.verr +
        (b.val.natAbs+q14 (b.dval.natAbs*hInt) S)*a.verr+a.verr*b.verr) S:ℝ)/S +
        (q14 (a.dval.natAbs*b.dval.natAbs*hInt*hInt) (S*S*S):ℝ)/S+1/S +
        (q14 hInt S:ℝ)/S by push_cast;ring]
    linarith [h1,hsplit]
  lip_bound δ hδ u₁ hu₁ u₂ hu₂:=by
    have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
    simp only [jMul]
    have hMa:=q35 hS ha hδ hu₁
    have hMb:=q35 hS hb hδ hu₂
    have hEq:fa δ u₁*fb δ u₁ - fa δ u₂*fb δ u₂ =
        fa δ u₁*(fb δ u₁ - fb δ u₂)+fb δ u₂*(fa δ u₁ - fa δ u₂):=by ring
    rw [hEq]
    have htri : |fa δ u₁*(fb δ u₁ - fb δ u₂)+fb δ u₂*(fa δ u₁ - fa δ u₂)| ≤
        |fa δ u₁| * |fb δ u₁ - fb δ u₂| + |fb δ u₂| * |fa δ u₁ - fa δ u₂| := by
      simpa [abs_mul] using abs_add_le (fa δ u₁*(fb δ u₁ - fb δ u₂)) (fb δ u₂*(fa δ u₁ - fa δ u₂))
    refine htri.trans ?_
    set Ma:Nat:=a.val.natAbs+q14 (a.dval.natAbs*hInt) S+a.verr+q14 (a.lip*RInt) S
    set Mb:Nat:=b.val.natAbs+q14 (b.dval.natAbs*hInt) S+b.verr+q14 (b.lip*RInt) S
    have h1 : |fa δ u₁| * |fb δ u₁ - fb δ u₂| ≤ ((Ma:ℝ)/S)*(((b.lip:ℝ)/S)*dist u₁ u₂) :=
      mul_le_mul hMa (hb.lip_bound δ hδ u₁ hu₁ u₂ hu₂) (abs_nonneg _) (by positivity)
    have h2 : |fb δ u₂| * |fa δ u₁ - fa δ u₂| ≤ ((Mb:ℝ)/S)*(((a.lip:ℝ)/S)*dist u₁ u₂) :=
      mul_le_mul hMb (ha.lip_bound δ hδ u₁ hu₁ u₂ hu₂) (abs_nonneg _) (by positivity)
    have hc:=q16 (Ma*b.lip+Mb*a.lip) hS
    have hsum:((Ma:ℝ)/S)*(((b.lip:ℝ)/S)*dist u₁ u₂)+((Mb:ℝ)/S)*(((a.lip:ℝ)/S)*dist u₁ u₂) ≤
        ((q14 (Ma*b.lip+Mb*a.lip) S:ℝ)/S)*dist u₁ u₂:=by
      have hfactor:((Ma:ℝ)/S)*(((b.lip:ℝ)/S)*dist u₁ u₂)+((Mb:ℝ)/S)*(((a.lip:ℝ)/S)*dist u₁ u₂) =
          (((Ma*b.lip+Mb*a.lip:Nat):ℝ)/S/S)*dist u₁ u₂:=by
        push_cast;ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hSR.le) dist_nonneg
    have hfin:=(add_le_add h1 h2).trans hsum
    simpa [Ma,Mb,add_assoc] using hfin
  rem_bound δ hδ u₁ hu₁ u₂ hu₂:=by
    have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
    simp only [jMul,ha.grad_len]
    set Da:Nat:=q14 (a.dval.natAbs*hInt) S+a.verr+q14 (a.lip*RInt) S
    set Db:Nat:=q14 (b.dval.natAbs*hInt) S+b.verr+q14 (b.lip*RInt) S
    have hDa:=q34 hS ha hδ hu₁
    have hDb:=q34 hS hb hδ hu₂
    let gaS:ℝ:=∑ k:Fin m,((a.grad.getD (↑k) 0:ℝ)/S)*(u₁ k-u₂ k)
    let gbS:ℝ:=∑ k:Fin m,((b.grad.getD (↑k) 0:ℝ)/S)*(u₁ k-u₂ k)
    let gprod:ℝ:=∑ k:Fin m,((((List.zipWith (fun ga gb=>(a.val*gb+b.val*ga)/(S:Int)) a.grad b.grad).getD (↑k) 0:Int):ℝ)/S)*(u₁ k-u₂ k)
    have hgrad_err : |((a.val:ℝ)/S)*gbS+((b.val:ℝ)/S)*gaS-gprod| ≤ ((m:ℝ)/S)*dist u₁ u₂:=by
      have hdiff_sum:((a.val:ℝ)/S)*gbS+((b.val:ℝ)/S)*gaS-gprod =
          ∑ k:Fin m,(((a.val:ℝ)*(b.grad.getD (↑k) 0:ℝ)+b.val*(a.grad.getD (↑k) 0:ℝ))/S^2 -
            (((a.val*b.grad.getD (↑k) 0+b.val*a.grad.getD (↑k) 0)/(S:Int):Int):ℝ)/S)*(u₁ k-u₂ k):=by
        simp only [gaS,gbS,gprod,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _=>?_
        have hka:(k:Nat) < a.grad.length:=ha.grad_len ▸ k.isLt
        have hkb:(k:Nat) < b.grad.length:=hb.grad_len ▸ k.isLt
        rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
          List.getElem?_zipWith,List.getElem?_eq_getElem hka,List.getElem?_eq_getElem hkb]
        simp only [Option.getD_some]
        ring
      rw [hdiff_sum]
      calc
        |∑ k:Fin m,_| ≤ ∑ k:Fin m,|((a.val:ℝ)*(b.grad.getD (↑k) 0:ℝ)+b.val*(a.grad.getD (↑k) 0:ℝ))/S^2 -
            (((a.val*b.grad.getD (↑k) 0+b.val*a.grad.getD (↑k) 0)/(S:Int):Int):ℝ)/S| * |u₁ k-u₂ k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _=>by rw [abs_mul])
        _ ≤ ∑ k:Fin m,(1/(S:ℝ))*dist u₁ u₂:=by
          refine Finset.sum_le_sum fun k _=>?_
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
          · rw [abs_sub_comm]
            exact_mod_cast q18 (a.val*b.grad.getD (↑k) 0+b.val*a.grad.getD (↑k) 0) hS
          · rw [dist_eq_norm]
            exact norm_le_pi_norm (u₁ - u₂) k
        _=((m:ℝ)/S)*dist u₁ u₂:=by
          simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
    have hEq:fa δ u₁*fb δ u₁ - fa δ u₂*fb δ u₂ - gprod =
        (fa δ u₁ - (a.val:ℝ)/S)*(fb δ u₁ - fb δ u₂) +
        (fb δ u₂ - (b.val:ℝ)/S)*(fa δ u₁ - fa δ u₂) +
        ((a.val:ℝ)/S)*(fb δ u₁ - fb δ u₂ - gbS) +
        ((b.val:ℝ)/S)*(fa δ u₁ - fa δ u₂ - gaS) +
        (((a.val:ℝ)/S)*gbS+((b.val:ℝ)/S)*gaS-gprod):=by ring
    rw [hEq]
    have ht1 : |(fa δ u₁ - (a.val:ℝ)/S)*(fb δ u₁ - fb δ u₂)| ≤ ((Da:ℝ)/S)*(((b.lip:ℝ)/S)*dist u₁ u₂):=by
      rw [abs_mul];exact mul_le_mul hDa (hb.lip_bound δ hδ u₁ hu₁ u₂ hu₂) (abs_nonneg _) (by positivity)
    have ht2 : |(fb δ u₂ - (b.val:ℝ)/S)*(fa δ u₁ - fa δ u₂)| ≤ ((Db:ℝ)/S)*(((a.lip:ℝ)/S)*dist u₁ u₂):=by
      rw [abs_mul];exact mul_le_mul hDb (ha.lip_bound δ hδ u₁ hu₁ u₂ hu₂) (abs_nonneg _) (by positivity)
    have haval : |(a.val:ℝ)/S| = (a.val.natAbs:ℝ)/S:=by rw [abs_div,abs_of_pos hSR,q0]
    have hbval : |(b.val:ℝ)/S| = (b.val.natAbs:ℝ)/S:=by rw [abs_div,abs_of_pos hSR,q0]
    have ht3 : |((a.val:ℝ)/S)*(fb δ u₁ - fb δ u₂ - gbS)| ≤ ((a.val.natAbs:ℝ)/S)*(((b.rem:ℝ)/S)*dist u₁ u₂):=by
      rw [abs_mul,haval];exact mul_le_mul_of_nonneg_left (hb.rem_bound δ hδ u₁ hu₁ u₂ hu₂) (by positivity)
    have ht4 : |((b.val:ℝ)/S)*(fa δ u₁ - fa δ u₂ - gaS)| ≤ ((b.val.natAbs:ℝ)/S)*(((a.rem:ℝ)/S)*dist u₁ u₂):=by
      rw [abs_mul,hbval];exact mul_le_mul_of_nonneg_left (ha.rem_bound δ hδ u₁ hu₁ u₂ hu₂) (by positivity)
    have hc1:=q16 (Da*b.lip+Db*a.lip) hS
    have hc2:=q16 (a.val.natAbs*b.rem+b.val.natAbs*a.rem) hS
    have htri : |((fa δ u₁ - (a.val:ℝ)/S)*(fb δ u₁ - fb δ u₂)) +
        ((fb δ u₂ - (b.val:ℝ)/S)*(fa δ u₁ - fa δ u₂)) +
        (((a.val:ℝ)/S)*(fb δ u₁ - fb δ u₂ - gbS)) +
        (((b.val:ℝ)/S)*(fa δ u₁ - fa δ u₂ - gaS)) +
        (((a.val:ℝ)/S)*gbS+((b.val:ℝ)/S)*gaS-gprod)| ≤
        |(fa δ u₁ - (a.val:ℝ)/S)*(fb δ u₁ - fb δ u₂)| +
        |(fb δ u₂ - (b.val:ℝ)/S)*(fa δ u₁ - fa δ u₂)| +
        |((a.val:ℝ)/S)*(fb δ u₁ - fb δ u₂ - gbS)| +
        |((b.val:ℝ)/S)*(fa δ u₁ - fa δ u₂ - gaS)| +
        |((a.val:ℝ)/S)*gbS+((b.val:ℝ)/S)*gaS-gprod| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    have hdnn:(0:ℝ) ≤ dist u₁ u₂:=dist_nonneg
    have hb1:((Da:ℝ)/S)*(((b.lip:ℝ)/S)*dist u₁ u₂)+((Db:ℝ)/S)*(((a.lip:ℝ)/S)*dist u₁ u₂) ≤
        ((q14 (Da*b.lip+Db*a.lip) S:ℝ)/S)*dist u₁ u₂:=by
      rw [show ((Da:ℝ)/S)*(((b.lip:ℝ)/S)*dist u₁ u₂)+((Db:ℝ)/S)*(((a.lip:ℝ)/S)*dist u₁ u₂) =
        (((Da*b.lip+Db*a.lip:Nat):ℝ)/S/S)*dist u₁ u₂ by push_cast;ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc1 hSR.le) hdnn
    have hb2:((a.val.natAbs:ℝ)/S)*(((b.rem:ℝ)/S)*dist u₁ u₂)+((b.val.natAbs:ℝ)/S)*(((a.rem:ℝ)/S)*dist u₁ u₂) ≤
        ((q14 (a.val.natAbs*b.rem+b.val.natAbs*a.rem) S:ℝ)/S)*dist u₁ u₂:=by
      rw [show ((a.val.natAbs:ℝ)/S)*(((b.rem:ℝ)/S)*dist u₁ u₂)+((b.val.natAbs:ℝ)/S)*(((a.rem:ℝ)/S)*dist u₁ u₂) =
        (((a.val.natAbs*b.rem+b.val.natAbs*a.rem:Nat):ℝ)/S/S)*dist u₁ u₂ by push_cast;ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc2 hSR.le) hdnn
    have hRhs:((q14 (Da*b.lip+Db*a.lip) S:ℝ)/S)*dist u₁ u₂ +
        ((q14 (a.val.natAbs*b.rem+b.val.natAbs*a.rem) S:ℝ)/S)*dist u₁ u₂ +
        ((m:ℝ)/S)*dist u₁ u₂ =
        ((q14 (Da*b.lip+Db*a.lip) S+q14 (a.val.natAbs*b.rem+b.val.natAbs*a.rem) S+m:Nat):ℝ)/S*dist u₁ u₂:=by
      push_cast;ring
    linarith [htri,ht1,ht2,ht3,ht4,hgrad_err,hb1,hb2,hRhs]
lemma q37 {m:ℕ} (cs:List Int) (jets:List Jet) (hjm:jets.length=m)
    (g:Jet→Int) :
    (q22 cs (jets.map g):ℝ)=∑ j:Fin m,(cs.getD (j:Nat) 0:ℝ)*(g (jets.getD (j:Nat) default):ℝ):=by
  subst hjm
  induction jets generalizing cs with
  | nil=>simp [q22]
  | cons jt rest ih =>
    cases cs with
    | nil=>simp [q22]
    | cons c cs' =>
      simp only [List.map_cons,q22,List.length_cons,Fin.sum_univ_succ,Fin.val_zero,
        List.getD_cons_zero,Fin.val_succ,List.getD_cons_succ,Int.cast_add,Int.cast_mul]
      rw [ih cs']
lemma q38 {m:ℕ} (cs:List Int) (jets:List Jet) (hjm:jets.length=m)
    (g:Jet→Nat) :
    (q23 cs (jets.map g):ℝ)=∑ j:Fin m,|(cs.getD (j:Nat) 0:ℝ)| * (g (jets.getD (j:Nat) default):ℝ):=by
  subst hjm
  induction jets generalizing cs with
  | nil=>simp [q23]
  | cons jt rest ih =>
    cases cs with
    | nil=>simp [q23]
    | cons c cs' =>
      simp only [List.map_cons,q23,List.length_cons,Fin.sum_univ_succ,Fin.val_zero,
        List.getD_cons_zero,Fin.val_succ,List.getD_cons_succ,Nat.cast_add,Nat.cast_mul,q0]
      rw [ih cs']
lemma q39 (m:ℕ) (f:Nat→Nat) (init:Nat) :
    (List.range m).foldl (fun acc k=>acc+f k) init=init+∑ k:Fin m,f (k:Nat):=by
  induction m generalizing init with
  | zero=>simp
  | succ m ih =>
    rw [List.range_succ,List.foldl_concat,ih,Fin.sum_univ_castSucc]
    simp;ring
lemma q40 {m:ℕ} (S Sc hInt RInt:Nat) (C:List (List Int))
    (jets:List Jet) (F:ℝ→(Fin m→ℝ)→(Fin m→ℝ))
    (hchk:q25 m S Sc hInt RInt C jets=true)
    (hvalid : ∀ j:Fin m,q56 S hInt RInt (jets.getD j default) (fun δ u=>F δ u j)) :
    ∀ δ : ℝ,|δ| ≤ (hInt:ℝ)/(S:ℝ) →
      ∃ u ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ)),F δ u=0:=by
  intro δ hδ
  simp only [q25,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hRpos,hSpos⟩,hScpos⟩,hClen⟩,hjlen⟩,hgradlen⟩,hrows⟩
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hSpos
  have hScR:(0:ℝ) < (Sc:ℝ):=Nat.cast_pos.mpr hScpos
  have hRR:(0:ℝ) < (RInt:ℝ)/(S:ℝ):=div_pos (Nat.cast_pos.mpr hRpos) hSR
  let C_mat:Matrix (Fin m) (Fin m) ℝ:=fun i j=>((C.getD i []).getD j 0:ℝ)/(Sc:ℝ)
  let J₀ : Matrix (Fin m) (Fin m) ℝ:=fun j k=>(((jets.getD j default).grad.getD k 0:Int):ℝ)/(S:ℝ)
  let remB:Fin m→ℝ:=fun i =>
    (∑ j:Fin m,|((C.getD i []).getD j 0:ℝ)| * ((jets.getD j default).rem:ℝ))/((Sc:ℝ)*(S:ℝ))
  refine q13 (F δ) C_mat J₀ ((RInt:ℝ)/S) hRR remB
    (fun i=>by positivity) ?_ ?_ ?_
  · intro i
    have hrow:=hrows i i.isLt
    simp only [q24,Bool.and_eq_true,decide_eq_true_eq] at hrow
    have hdisp:=hrow.1
    set crow:=C.getD (i:Nat) []
    have hdispR:2*((((q22 crow (jets.map (·.val))).natAbs:Nat):ℝ) +
        (q14 ((q22 crow (jets.map (·.dval))).natAbs*hInt) S:ℝ) +
        (q23 crow (jets.map (·.verr)):ℝ)) ≤ (Sc:ℝ)*(RInt:ℝ):=by
      exact_mod_cast hdisp
    simp only [C_mat,Matrix.mulVec,dotProduct]
    have hsum : ∑ j:Fin m,(↑(crow.getD (↑j) 0)/↑Sc)*F δ 0 j =
        (∑ j:Fin m,(↑(crow.getD (↑j) 0)/↑Sc)*((((jets.getD j default).val:ℝ)+(jets.getD j default).dval*δ)/S)) +
        (∑ j:Fin m,(↑(crow.getD (↑j) 0)/↑Sc)*(F δ 0 j-((((jets.getD j default).val:ℝ)+(jets.getD j default).dval*δ)/S))):=by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _=>by ring
    rw [hsum]
    have hpart1 : |∑ j:Fin m,(↑(crow.getD (↑j) 0)/↑Sc)*((((jets.getD j default).val:ℝ)+(jets.getD j default).dval*δ)/S)| =
        |((q22 crow (jets.map (·.val)):ℝ)+(q22 crow (jets.map (·.dval)):ℝ)*δ)/((Sc:ℝ)*S)| := by
      rw [q37 crow jets hjlen,q37 crow jets hjlen]
      congr 1
      simp only [Finset.sum_mul,← Finset.sum_add_distrib]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _=>by ring
    have hb1 : |((q22 crow (jets.map (·.val)):ℝ)+(q22 crow (jets.map (·.dval)):ℝ)*δ)/((Sc:ℝ)*S)| ≤
        (((q22 crow (jets.map (·.val))).natAbs:ℝ)+(q14 ((q22 crow (jets.map (·.dval))).natAbs*hInt) S:ℝ))/((Sc:ℝ)*S):=by
      rw [abs_div,abs_of_pos (mul_pos hScR hSR),div_le_div_iff_of_pos_right (mul_pos hScR hSR)]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [q0]
      · rw [abs_mul,← q0]
        calc
          ((q22 crow (jets.map (·.dval))).natAbs:ℝ) * |δ|
            ≤ ((q22 crow (jets.map (·.dval))).natAbs:ℝ)*(hInt/S) :=
              mul_le_mul_of_nonneg_left hδ (by positivity)
          _=(↑((q22 crow (jets.map (·.dval))).natAbs*hInt):ℝ)/S:=by push_cast;ring
          _ ≤ (q14 ((q22 crow (jets.map (·.dval))).natAbs*hInt) S:ℝ):=q16 _ hSpos
    have hb2 : |∑ j:Fin m,(↑(crow.getD (↑j) 0)/↑Sc)*(F δ 0 j-((((jets.getD j default).val:ℝ)+(jets.getD j default).dval*δ)/S))| ≤
        (q23 crow (jets.map (·.verr)):ℝ)/((Sc:ℝ)*S):=by
      rw [q38 crow jets hjlen]
      calc
        |∑ j:Fin m,_| ≤ ∑ j:Fin m,|(↑(crow.getD (↑j) 0)/↑Sc)*(F δ 0 j-((((jets.getD j default).val:ℝ)+(jets.getD j default).dval*δ)/S))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j:Fin m,(|(crow.getD (↑j) 0:ℝ)| / Sc)*(((jets.getD j default).verr:ℝ)/S):=by
          refine Finset.sum_le_sum fun j _=>?_
          rw [abs_mul,abs_div,abs_of_pos hScR]
          exact mul_le_mul_of_nonneg_left ((hvalid j).val_bound δ hδ) (by positivity)
        _=(∑ j:Fin m,|(crow.getD (↑j) 0:ℝ)| * ((jets.getD j default).verr:ℝ))/(Sc*S):=by
          rw [Finset.sum_div];refine Finset.sum_congr rfl fun j _=>by ring
    have hb1' : |∑ j:Fin m,(↑(crow.getD (↑j) 0)/↑Sc)*((((jets.getD j default).val:ℝ)+(jets.getD j default).dval*δ)/S)| ≤
        (((q22 crow (jets.map (·.val))).natAbs:ℝ)+(q14 ((q22 crow (jets.map (·.dval))).natAbs*hInt) S:ℝ))/((Sc:ℝ)*S):=by
      rw [hpart1];exact hb1
    have htri:=(abs_add_le _ _).trans (add_le_add hb1' hb2)
    have hgoal:((((q22 crow (jets.map (·.val))).natAbs:ℝ) +
        (q14 ((q22 crow (jets.map (·.dval))).natAbs*hInt) S:ℝ))/((Sc:ℝ)*S)) +
        (q23 crow (jets.map (·.verr)):ℝ)/((Sc:ℝ)*S) ≤ ((RInt:ℝ)/S)/2:=by
      rw [← add_div,div_le_div_iff₀ (mul_pos hScR hSR) (by positivity)]
      have hRR2:((RInt:ℝ)/S)*(Sc*S)=Sc*RInt:=by field_simp [hSR.ne']
      linarith
    linarith [htri,hgoal]
  · intro i
    have hrow:=hrows i i.isLt
    simp only [q24,Bool.and_eq_true,decide_eq_true_eq] at hrow
    have hcontr:2*(((List.range m).foldl (fun acc k =>
        acc+((if k=(i:Nat) then (Sc*S:Int) else 0) -
          q22 (C.getD (i:Nat) []) (jets.map (fun jt=>jt.grad.getD k 0))).natAbs) 0:Nat) +
        (q23 (C.getD (i:Nat) []) (jets.map (·.rem)):Nat):ℝ) ≤ (Sc:ℝ)*(S:ℝ):=by
      have hc:=hrow.2
      exact_mod_cast hc
    rw [q39] at hcontr
    simp only [zero_add] at hcontr
    have he0 : ∑ k:Fin m,|(1-C_mat*J₀) i k| =
        (∑ k:Fin m,|(((if (k:Nat)=(i:Nat) then (Sc*S:Int) else 0) -
          q22 (C.getD (i:Nat) []) (jets.map (fun jt=>jt.grad.getD k 0))).natAbs:ℝ)|)/((Sc:ℝ)*S):=by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _=>?_
      rw [q0]
      have hid:(1-C_mat*J₀) i k =
          (((if (k:Nat)=(i:Nat) then (Sc*S:Int) else 0) -
            q22 (C.getD (i:Nat) []) (jets.map (fun jt=>jt.grad.getD k 0)):Int):ℝ)/((Sc:ℝ)*S):=by
        rw [Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply]
        dsimp only [C_mat,J₀]
        push_cast
        rw [q37 _ _ hjlen]
        have hif:(if i=k then (1:ℝ) else 0) =
            ((if (k:Nat)=(i:Nat) then (Sc*S:Int) else 0:Int):ℝ)/((Sc:ℝ)*S):=by
          split_ifs with h1 h2 h2
          · push_cast;field_simp [hScR.ne',hSR.ne']
          · exact absurd (congrArg Fin.val h1.symm) h2
          · exact absurd (Fin.ext h2.symm) h1
          · simp
        have hsum2:(∑ j:Fin m,(((C.getD (↑i) []).getD (↑j) 0:Int):ℝ)/(Sc:ℝ) *
              ((((jets.getD (↑j) default).grad.getD (↑k) 0:Int):ℝ)/(S:ℝ))) =
            (∑ j:Fin m,(((C.getD (↑i) []).getD (↑j) 0:Int):ℝ) *
              (((jets.getD (↑j) default).grad.getD (↑k) 0:Int):ℝ))/((Sc:ℝ)*(S:ℝ)):=by
          rw [Finset.sum_div];refine Finset.sum_congr rfl fun j _=>by ring
        rw [hif,hsum2,← sub_div]
        congr 1
        push_cast
        rfl
      rw [hid,abs_div,abs_of_pos (mul_pos hScR hSR),abs_abs]
    have hrem_eq:remB i=(q23 (C.getD (i:Nat) []) (jets.map (·.rem)):ℝ)/((Sc:ℝ)*S):=by
      simp only [remB,q38 _ _ hjlen]
    rw [he0,hrem_eq,← add_div,div_le_iff₀ (mul_pos hScR hSR)]
    have habs_nat : ∀ k:Fin m,|(((if (k:Nat)=(i:Nat) then (Sc*S:Int) else 0) -
        q22 (C.getD (↑i) []) (jets.map (fun jt=>jt.grad.getD (↑k) 0))).natAbs:ℝ)| =
        (((if (k:Nat)=(i:Nat) then (Sc*S:Int) else 0) -
          q22 (C.getD (↑i) []) (jets.map (fun jt=>jt.grad.getD (↑k) 0))).natAbs:ℝ):=fun _=>abs_of_nonneg (by positivity)
    simp only [habs_nat]
    push_cast at hcontr
    linarith
  · intro x hx y hy i
    simp only [C_mat,J₀,remB,Matrix.mulVec,dotProduct,Pi.sub_apply]
    calc
      |∑ j:Fin m,_| ≤ ∑ j:Fin m,|↑((C.getD (↑i) []).getD (↑j) 0)/↑Sc| *
          |F δ x j-F δ y j - ∑ k:Fin m,(↑((jets.getD (↑j) default).grad.getD (↑k) 0)/↑S)*(x k-y k)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>by rw [abs_mul])
      _ ≤ ∑ j:Fin m,(|(↑((C.getD (↑i) []).getD (↑j) 0):ℝ)| / Sc) *
          ((((jets.getD (↑j) default).rem:ℝ)/S)*dist x y):=by
        refine Finset.sum_le_sum fun j _=>?_
        rw [abs_div,abs_of_pos hScR]
        exact mul_le_mul_of_nonneg_left ((hvalid j).rem_bound δ hδ x hx y hy) (by positivity)
      _=_:=by
        rw [Finset.sum_div,Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _=>by ring
end JetEngine
section EquivAndJetBox
lemma q41 {n:ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (e:Fin (n+1) ≃ α) (K:Matrix α α ℝ) (d S : α→ℝ)
    (hsymm : ∀ a b,K a b=K b a)
    (hdiag : ∀ a,K a a=1)
    (hoff : ∀ a b,a ≠ b→1 < K a b∧K a b < 2)
    (hd : ∀ a,0 < d a)
    (hS : ∀ a,0 < S a)
    (hkerK : ∀ v : α→ℝ,K.mulVec v=0→v=0)
    (hgram : ∀ a b,(3*K a b-(K a b) ^ 3)/2 =
      4*(∑ p : α,d p ^ 2*K a p*K p b -
        (∑ p : α,d p*K a p)*(∑ q : α,d q*K q b)/((Fintype.card α : ℕ):ℝ)))
    (hkerH : ∀ a,∑ b : α,((3*K a b-(K a b) ^ 3)/2)*S b=0) :
    HasRegularMorley (fun i j=>K (e i) (e j)):=by
  let K' : ShapeMatrix n:=fun i j=>K (e i) (e j)
  have hcard:Fintype.card α=n+1:=by
    rw [← Fintype.card_fin (n+1)]
    exact Fintype.card_congr e.symm
  refine q11 K' (fun i=>d (e i)) (fun i=>S (e i))
    (fun i j=>hsymm (e i) (e j))
    (fun i=>hdiag (e i))
    (fun i j hij=>hoff (e i) (e j) (e.injective.ne hij))
    (fun i=>hd (e i))
    (fun i=>hS (e i)) ?_ ?_ ?_
  · refine q1 fun v hv=>?_
    have hv' : K.mulVec (fun a=>v (e.symm a))=0:=by
      ext a
      have ha:=congr_fun hv (e.symm a)
      simp only [Matrix.mulVec,dotProduct,Pi.zero_apply] at ha ⊢
      have hsum:(∑ x : α,K a x*v (e.symm x))=∑ j:Fin (n+1),K' (e.symm a) j*v j:=by
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun j _=>?_
        dsimp only [K']
        rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
      rw [hsum]
      exact ha
    have hz:=hkerK _ hv'
    ext i
    simpa using congr_fun hz (e i)
  · ext i j
    simp only [normalGram,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,centeredWeight]
    rw [hgram (e i) (e j)]
    congr 1
    dsimp only [K']
    have hs1 : ∀ x:Fin (n+1),
        (∑ x_1:Fin (n+1),K (e i) (e x_1) *
          ((if x_1=x then d (e x_1) ^ 2 else 0)-d (e x_1)*d (e x)/(↑n+1:ℝ)))*K (e x) (e j) =
        ∑ x_1:Fin (n+1),
          (K (e i) (e x_1)*(if x_1=x then d (e x_1) ^ 2 else 0)*K (e x) (e j) -
           K (e i) (e x_1)*(d (e x_1)*d (e x)/(↑n+1:ℝ))*K (e x) (e j)):=by
      intro x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x_1 _=>?_
      ring
    simp_rw [hs1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_sub_distrib]
    have hA:(∑ x₁ : Fin (n+1),∑ x:Fin (n+1),K (e i) (e x₁)*(if x₁=x then d (e x₁) ^ 2 else 0)*K (e x) (e j)) =
        ∑ p : α,d p ^ 2*K (e i) p*K p (e j):=by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun x₁ _=>?_
      have hs:(∑ x:Fin (n+1),K (e i) (e x₁)*(if x₁=x then d (e x₁) ^ 2 else 0)*K (e x) (e j)) =
          K (e i) (e x₁)*d (e x₁) ^ 2*K (e x₁) (e j):=by
        rw [Finset.sum_eq_single x₁]
        · simp only [↓reduceIte]
        · intro x _ hne;simp [hne.symm]
        · intro hx;exact absurd (Finset.mem_univ x₁) hx
      rw [hs];ring
    have hB:(∑ x₁ : Fin (n+1),∑ x:Fin (n+1),K (e i) (e x₁)*(d (e x₁)*d (e x)/(↑n+1:ℝ))*K (e x) (e j)) =
        (∑ p : α,d p*K (e i) p)*(∑ q : α,d q*K q (e j))/((Fintype.card α : ℕ):ℝ):=by
      have hp:(∑ p : α,d p*K (e i) p)=∑ x₁ : Fin (n+1),d (e x₁)*K (e i) (e x₁) :=
        (Equiv.sum_comp e _).symm
      have hq:(∑ q : α,d q*K q (e j))=∑ x:Fin (n+1),d (e x)*K (e x) (e j) :=
        (Equiv.sum_comp e _).symm
      rw [hp,hq,hcard,Finset.sum_mul_sum,Finset.sum_div]
      refine Finset.sum_congr rfl fun x₁ _=>?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _=>?_
      push_cast;ring
    rw [hA,hB]
  · ext i
    simp only [Matrix.mulVec,dotProduct,normalGram,Pi.zero_apply]
    dsimp only [K']
    rw [Equiv.sum_comp e (fun b=>(3*K (e i) b-K (e i) b ^ 3)/2*S b)]
    exact hkerH (e i)
lemma q42 {n:ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (e:Fin (n+1) ≃ α) (K:Matrix α α ℝ)
    (hnr : ∀ a b : α,a ≠ b→∃ c : α,c ≠ a∧c ≠ b∧K a c ≠ K b c) :
    NoReflection (fun i j=>K (e i) (e j)):=by
  intro i j hij
  obtain ⟨c,hca,hcb,hne⟩:=hnr (e i) (e j) (e.injective.ne hij)
  refine ⟨e.symm c,?_,?_,?_⟩
  · intro h;apply hca;simpa using congrArg e h
  · intro h;apply hcb;simpa using congrArg e h
  · simpa using hne
def q43 (S hInt RInt:Nat) (jt:Jet):Nat :=
  q14 (jt.dval.natAbs*hInt) S+jt.verr+q14 (jt.lip*RInt) S
lemma q44 {m S hInt RInt:Nat} (hS:0 < S) {jt:Jet} {f:ℝ→(Fin m→ℝ)→ℝ}
    (hjt:q56 S hInt RInt jt f) (hchk:decide (q43 S hInt RInt jt < jt.val.natAbs)=true)
    {δ : ℝ} (hδ : |δ| ≤ (hInt:ℝ)/(S:ℝ))
    {u:Fin m→ℝ} (hu:u ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ))) :
    f δ u ≠ 0:=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hlt:(q43 S hInt RInt jt:ℝ) < (jt.val.natAbs:ℝ):=by
    exact_mod_cast (decide_eq_true_eq.mp hchk)
  have hsub:=q34 hS hjt hδ hu
  intro hf0
  rw [hf0,zero_sub,abs_neg,abs_div,abs_of_pos hSR,← q0] at hsub
  have h1:=hsub.trans_lt (div_lt_div_of_pos_right hlt hSR)
  exact lt_irrefl _ h1
lemma q45 {m S hInt RInt:Nat} (hS:0 < S) {jt:Jet} {f:ℝ→(Fin m→ℝ)→ℝ}
    (hjt:q56 S hInt RInt jt f) (hchk:decide ((q43 S hInt RInt jt:Int) < jt.val)=true)
    {δ : ℝ} (hδ : |δ| ≤ (hInt:ℝ)/(S:ℝ))
    {u:Fin m→ℝ} (hu:u ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ))) :
    0 < f δ u:=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hlt:(q43 S hInt RInt jt:ℝ) < (jt.val:ℝ):=by
    exact_mod_cast (decide_eq_true_eq.mp hchk)
  have hsub:=(abs_le.mp (q34 hS hjt hδ hu)).1
  dsimp only [q43] at hlt ⊢
  have:((jt.val:ℝ)-(q14 (jt.dval.natAbs*hInt) S+jt.verr+q14 (jt.lip*RInt) S:Nat))/(S:ℝ) ≤ f δ u:=by
    push_cast at hsub ⊢
    linarith [hsub,show ((jt.val:ℝ)-((q14 (jt.dval.natAbs*hInt) S:ℝ)+jt.verr+q14 (jt.lip*RInt) S))/(S:ℝ) =
      (jt.val:ℝ)/S-((q14 (jt.dval.natAbs*hInt) S:ℝ)+jt.verr+q14 (jt.lip*RInt) S)/S by ring]
  exact lt_of_lt_of_le (div_pos (sub_pos.mpr hlt) hSR) this
lemma q46 {m S hInt RInt:Nat} (hS:0 < S) {jt:Jet} {f:ℝ→(Fin m→ℝ)→ℝ}
    (hjt:q56 S hInt RInt jt f) (hchk:decide (jt.val+(q43 S hInt RInt jt:Int) < 0)=true)
    {δ : ℝ} (hδ : |δ| ≤ (hInt:ℝ)/(S:ℝ))
    {u:Fin m→ℝ} (hu:u ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ))) :
    f δ u < 0:=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hlt:(jt.val:ℝ)+(q43 S hInt RInt jt:ℝ) < 0:=by
    exact_mod_cast (decide_eq_true_eq.mp hchk)
  have hsub:=(abs_le.mp (q34 hS hjt hδ hu)).2
  dsimp only [q43] at hlt ⊢
  have:f δ u ≤ ((jt.val:ℝ)+(q14 (jt.dval.natAbs*hInt) S+jt.verr+q14 (jt.lip*RInt) S:Nat))/(S:ℝ):=by
    push_cast at hsub ⊢
    linarith [hsub,show ((jt.val:ℝ)+((q14 (jt.dval.natAbs*hInt) S:ℝ)+jt.verr+q14 (jt.lip*RInt) S))/(S:ℝ) =
      (jt.val:ℝ)/S+((q14 (jt.dval.natAbs*hInt) S:ℝ)+jt.verr+q14 (jt.lip*RInt) S)/S by ring]
  exact lt_of_le_of_lt this (div_neg_of_neg_of_pos hlt hSR)
lemma q47 {m S hInt RInt:Nat} (hS:0 < S) {jt:Jet} {f:ℝ→(Fin m→ℝ)→ℝ}
    (hjt:q56 S hInt RInt jt f)
    (hchk:(decide ((S:Int)+(q43 S hInt RInt jt:Int) < jt.val) &&
      decide (jt.val+(q43 S hInt RInt jt:Int) < 2*(S:Int)))=true)
    {δ : ℝ} (hδ : |δ| ≤ (hInt:ℝ)/(S:ℝ))
    {u:Fin m→ℝ} (hu:u ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ))) :
    1 < f δ u∧f δ u < 2:=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hchk
  have hlo:(S:ℝ)+(q43 S hInt RInt jt:ℝ) < (jt.val:ℝ):=by exact_mod_cast hchk.1
  have hhi:(jt.val:ℝ)+(q43 S hInt RInt jt:ℝ) < 2*(S:ℝ):=by exact_mod_cast hchk.2
  have hsub:=abs_le.mp (q34 hS hjt hδ hu)
  dsimp only [q43] at hlo hhi
  constructor
  · have h1:=div_lt_div_of_pos_right hlo hSR
    have hEq:((S:ℝ)+(q14 (jt.dval.natAbs*hInt) S+jt.verr+q14 (jt.lip*RInt) S:Nat))/(S:ℝ) =
        1+((q14 (jt.dval.natAbs*hInt) S+jt.verr+q14 (jt.lip*RInt) S:Nat):ℝ)/(S:ℝ):=by
      field_simp [hSR.ne']
    linarith [hsub.1,h1,hEq]
  · have h2:=div_lt_div_of_pos_right hhi hSR
    have hEq:((jt.val:ℝ)+(q14 (jt.dval.natAbs*hInt) S+jt.verr+q14 (jt.lip*RInt) S:Nat))/(S:ℝ) =
        (jt.val:ℝ)/(S:ℝ)+((q14 (jt.dval.natAbs*hInt) S+jt.verr+q14 (jt.lip*RInt) S:Nat):ℝ)/(S:ℝ):=by
      ring
    have h2S:(2*(S:ℝ))/(S:ℝ)=2:=by field_simp [hSR.ne']
    linarith [hsub.2,h2,hEq,h2S]
lemma q48 {m S hInt RInt:Nat} (hS:0 < S) (a:Jet) {fa:ℝ→(Fin m→ℝ)→ℝ}
    (ha:q56 S hInt RInt a fa) :
    q56 S hInt RInt
      (jSub (q21 3 a) (jMul (jMul a a S hInt RInt) a S hInt RInt))
      (fun δ u=>3*fa δ u-(fa δ u) ^ 3):=by
  have h3:=q33 (3:Int) ha
  have ha2:=q36 hS ha ha
  have ha3:=q36 hS ha2 ha
  have hsub:=q32 h3 ha3
  have hEq:(fun δ u=>((3:Int):ℝ)*fa δ u-fa δ u*fa δ u*fa δ u) =
      (fun δ u=>3*fa δ u-(fa δ u) ^ 3):=by
    funext δ u;norm_num;ring
  rw [← hEq]
  exact hsub
lemma q49 {n:ℕ} (_hn:1 ≤ n) (i:Fin n) (a b:ℝ) :
    ∑ x:Fin n,(if x=i then a else b)=a+((n-1:ℕ):ℝ)*b:=by
  rw [← Finset.add_sum_erase Finset.univ (fun x:Fin n=>if x=i then a else b) (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : ∑ x ∈ Finset.univ.erase i,(if x=i then a else b)=((n-1:ℕ):ℝ)*b:=by
    have hc : ∀ x ∈ Finset.univ.erase i,(if x=i then a else b)=b :=
      fun x hx=>if_neg (Finset.mem_erase.mp hx).1
    rw [Finset.sum_congr rfl hc,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hrest]
lemma q50 {n:ℕ} (_hn:2 ≤ n) {i j:Fin n} (hij:i ≠ j) (a b c:ℝ) :
    ∑ x:Fin n,(if x=i then a else if x=j then b else c) =
      a+b+((n-2:ℕ):ℝ)*c:=by
  let f:Fin n→ℝ:=fun x=>if x=i then a else if x=j then b else c
  change (∑ x:Fin n,f x)=_
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
  have hj_mem:j ∈ Finset.univ.erase i:=Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem]
  have h1:f i=a:=by simp [f]
  have h2:f j=b:=by simp [f,hij.symm]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,f x=((n-2:ℕ):ℝ)*c:=by
    have hc : ∀ x ∈ (Finset.univ.erase i).erase j,f x=c:=by
      intro x hx
      have hxj:x ≠ j:=(Finset.mem_erase.mp hx).1
      have hxi:x ≠ i:=(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [f,hxi,hxj]
    rw [Finset.sum_congr rfl hc,Finset.sum_const,
      Finset.card_erase_of_mem hj_mem,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.sub_sub]
  rw [h1,h2,hrest];ring
lemma q51 {m S RInt:Nat} {u:Fin m→ℝ}
    (hu:u ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ))) (i:Fin m) :
    |u i| ≤ (RInt:ℝ)/(S:ℝ):=by
  have h1:=norm_le_pi_norm u i
  have h2 : ‖u‖ ≤ (RInt:ℝ)/(S:ℝ):=by
    simpa [Metric.mem_closedBall,dist_zero_right] using hu
  simpa [Real.norm_eq_abs] using h1.trans h2
lemma q52 {S:Nat} (hS:0 < S):q14 0 S=0:=by
  simp only [q14,zero_add]
  exact Nat.div_eq_of_lt (by omega)
lemma q53 {m S RInt:Nat} (hS:0 < S) (i:Nat) (x0:Int) :
    q43 S 0 RInt (jVar i x0 0 m S)=RInt:=by
  simp only [q43,jVar,Int.natAbs_zero,zero_mul]
  have h0:q14 0 S=0:=q52 hS
  have h1:q14 (S*RInt) S=RInt:=by
    simp only [q14]
    rw [show S*RInt+S-1=(S-1)+RInt*S by ring_nf;omega,Nat.add_mul_div_right _ _ hS,
      Nat.div_eq_of_lt (by omega),zero_add]
  rw [h0,h1,zero_add,zero_add]
lemma q54 {m S RInt:Nat} (hS:0 < S) (i1 i2:Nat) (x1 x2:Int) :
    q43 S 0 RInt (jSub (jVar i1 x1 0 m S) (jVar i2 x2 0 m S))=2*RInt:=by
  simp only [q43,jSub,jVar,sub_self,Int.natAbs_zero,zero_mul,add_zero]
  have h0:q14 0 S=0:=q52 hS
  have h2:q14 ((S+S)*RInt) S=2*RInt:=by
    simp only [q14]
    rw [show (S+S)*RInt+S-1=(S-1)+(2*RInt)*S by ring_nf;omega,
      Nat.add_mul_div_right _ _ hS,Nat.div_eq_of_lt (by omega),zero_add]
  rw [h0,h2,zero_add]
lemma q55 {α : Type*} [Fintype α] [DecidableEq α] (K:Matrix α α ℝ) (d S : α→ℝ)
    (hgram : ∀ a b,(3*K a b-K a b ^ 3)/2 =
      4*(∑ p,d p ^ 2*K a p*K p b-(∑ p,d p*K a p)*(∑ q,d q*K q b)/(Fintype.card α : ℝ)))
    (hdKS : ∀ p,d p*(∑ b,K p b*S b)=1)
    (hN:(Fintype.card α : ℝ) ≠ 0) :
    ∀ a,∑ b,((3*K a b-K a b ^ 3)/2)*S b=0:=by
  intro a
  have hga:=hgram a
  have h1 : ∑ b,∑ p,d p ^ 2*K a p*K p b*S b=∑ p,d p*K a p:=by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _=>?_
    have hp : ∑ b,d p ^ 2*K a p*K p b*S b=d p*K a p*(d p*∑ b,K p b*S b):=by
      simp_rw [Finset.mul_sum];refine Finset.sum_congr rfl fun b _=>?_;ring
    rw [hp,hdKS p,mul_one]
  have h2 : ∑ b,(∑ p,d p*K a p)*(∑ q,d q*K q b)/(Fintype.card α : ℝ)*S b =
      ∑ p,d p*K a p:=by
    have hq_sum : ∑ b,(∑ q,d q*K q b)*S b=(Fintype.card α : ℝ):=by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        ∑ q,∑ b,d q*K q b*S b=∑ q,d q*∑ b,K q b*S b:=by
          refine Finset.sum_congr rfl fun q _=>?_;simp_rw [Finset.mul_sum,mul_assoc]
        _=∑ _q : α,(1:ℝ):=Finset.sum_congr rfl fun q _=>hdKS q
        _=(Fintype.card α : ℝ):=by simp
    calc
      ∑ b,(∑ p,d p*K a p)*(∑ q,d q*K q b)/(Fintype.card α : ℝ)*S b
        = (∑ p,d p*K a p)/(Fintype.card α : ℝ)*∑ b,(∑ q,d q*K q b)*S b:=by
          rw [Finset.mul_sum];refine Finset.sum_congr rfl fun b _=>?_;ring
      _=(∑ p,d p*K a p)/(Fintype.card α : ℝ)*(Fintype.card α : ℝ):=by rw [hq_sum]
      _=∑ p,d p*K a p:=div_mul_cancel₀ _ hN
  calc
    ∑ b,((3*K a b-K a b ^ 3)/2)*S b
      = ∑ b,4*((∑ p,d p ^ 2*K a p*K p b -
          (∑ p,d p*K a p)*(∑ q,d q*K q b)/(Fintype.card α : ℝ))*S b):=by
        refine Finset.sum_congr rfl fun b _=>?_;rw [hga b,mul_assoc]
    _=4*∑ b,(∑ p,d p ^ 2*K a p*K p b*S b -
          (∑ p,d p*K a p)*(∑ q,d q*K q b)/(Fintype.card α : ℝ)*S b):=by
        rw [← Finset.mul_sum]
        refine congrArg (4*·) (Finset.sum_congr rfl fun b _=>?_)
        rw [sub_mul,Finset.sum_mul]
    _=0:=by rw [Finset.sum_sub_distrib,h1,h2,sub_self,mul_zero]
lemma q56.congr_fn {m S hInt RInt:Nat} {j:Jet} {f g:ℝ→(Fin m→ℝ)→ℝ}
    (h:q56 S hInt RInt j f) (heq : ∀ δ u,f δ u=g δ u) :
    q56 S hInt RInt j g:=by
  rwa [show f=g from funext fun δ=>funext (heq δ)] at h
def q57 (f:Nat→Jet):Nat→Jet
  | 0=>f 0
  | k+1=>jAdd (q57 f k) (f (k+1))
lemma q58 {m S hInt RInt:Nat} (f:Nat→Jet) (g:Nat→ℝ→(Fin m→ℝ)→ℝ)
    (hf : ∀ i,q56 S hInt RInt (f i) (g i)) :
    ∀ k,q56 S hInt RInt (q57 f k) (fun δ u=>∑ i ∈ Finset.range (k+1),g i δ u)
  | 0=>by simpa [q57] using hf 0
  | k+1=>by
    have h:=q31 (q58 f g hf k) (hf (k+1))
    exact h.congr_fn fun δ u=>(Finset.sum_range_succ (fun i=>g i δ u) (k+1)).symm
end EquivAndJetBox
section FamilyRook
def q59 (k m:ℕ) (p r s:ℝ):Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  fun a b =>
    if a=b then 1
    else if a.1=b.1 then p
    else if a.2=b.2 then r
    else s
lemma q60 (k m:ℕ) (p r s:ℝ) (a b:Fin k × Fin m) :
    q59 k m p r s a b=q59 k m p r s b a:=by
  simp only [q59]
  by_cases hab:a=b
  · subst hab;simp only [↓reduceIte]
  · have hba:b ≠ a:=Ne.symm hab
    by_cases h1:a.1=b.1
    · simp only [if_neg hab,if_neg hba,if_pos h1,if_pos h1.symm]
    · by_cases h2:a.2=b.2
      · simp only [if_neg hab,if_neg hba,if_neg h1,if_neg (Ne.symm h1),if_pos h2,if_pos h2.symm]
      · simp only [if_neg hab,if_neg hba,if_neg h1,if_neg (Ne.symm h1),if_neg h2,if_neg (Ne.symm h2)]
lemma q61 (k m:ℕ) (p r s:ℝ) (a:Fin k × Fin m) :
    q59 k m p r s a a=1:=by simp [q59]
lemma q62 (k m:ℕ) (p r s:ℝ)
    (hp:1 < p∧p < 2) (hr:1 < r∧r < 2) (hs:1 < s∧s < 2)
    (a b:Fin k × Fin m) (hab:a ≠ b) :
    1 < q59 k m p r s a b∧q59 k m p r s a b < 2:=by
  simp only [q59,hab,↓reduceIte]
  split_ifs <;> assumption
lemma q63 (k m:ℕ) (hk:2 ≤ k) (hm:3 ≤ m)
    (p r s:ℝ) (hps:p ≠ s) (hrs:r ≠ s) :
    ∀ a b:Fin k × Fin m,a ≠ b→∃ c:Fin k × Fin m,c ≠ a∧c ≠ b ∧
      q59 k m p r s a c ≠ q59 k m p r s b c:=by
  intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩ hab
  have ex_i : ∀ i:Fin k,∃ i' : Fin k,i' ≠ i:=by
    intro i
    by_cases h0:i=⟨0,by omega⟩
    · exact ⟨⟨1,by omega⟩,by simp [h0,Fin.ext_iff]⟩
    · exact ⟨⟨0,by omega⟩,Ne.symm h0⟩
  have ex_j1 : ∀ j:Fin m,∃ j' : Fin m,j' ≠ j:=by
    intro j
    by_cases h0:j=⟨0,by omega⟩
    · exact ⟨⟨1,by omega⟩,by simp [h0,Fin.ext_iff]⟩
    · exact ⟨⟨0,by omega⟩,Ne.symm h0⟩
  have ex_j2 : ∀ ja jb:Fin m,∃ jc:Fin m,jc ≠ ja∧jc ≠ jb:=by
    intro ja jb
    let s3:Finset (Fin m):={⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩}
    have hs3_card:s3.card=3:=by
      have h01:(⟨0,by omega⟩:Fin m) ≠ ⟨1,by omega⟩:=by simp [Fin.ext_iff]
      have h02:(⟨0,by omega⟩:Fin m) ≠ ⟨2,by omega⟩:=by simp [Fin.ext_iff]
      have h12:(⟨1,by omega⟩:Fin m) ≠ ⟨2,by omega⟩:=by simp [Fin.ext_iff]
      simp [s3,Finset.card_insert_of_notMem,h01,h02,h12]
    have hnot : ¬ s3 ⊆ ({ja,jb} : Finset (Fin m)):=by
      intro hsub
      have hle:=(Finset.card_le_card hsub).trans (Finset.card_le_two)
      omega
    obtain ⟨jc,_,hjnot⟩:=Finset.not_subset.mp hnot
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hjnot
    exact ⟨jc,hjnot.1,hjnot.2⟩
  by_cases hi:i₁=i₂
  · subst hi
    have hj:j₁ ≠ j₂:=fun h=>hab (by simp [h])
    obtain ⟨i₃,hi₃⟩:=ex_i i₁
    refine ⟨(i₃,j₁),?_,?_,?_⟩
    · simp [hi₃]
    · simp [hi₃]
    · simp only [q59]
      have hne1:(i₁,j₁) ≠ (i₃,j₁):=fun h=>hi₃ (congrArg Prod.fst h).symm
      have hne2:(i₁,j₂) ≠ (i₃,j₁):=fun h=>hi₃ (congrArg Prod.fst h).symm
      simp [hne1,hne2,hi₃.symm,hj.symm,hrs]
  · by_cases hj:j₁=j₂
    · subst hj
      obtain ⟨j₃,hj₃⟩:=ex_j1 j₁
      refine ⟨(i₁,j₃),?_,?_,?_⟩
      · simp [hj₃]
      · simp [hi]
      · simp only [q59]
        have hne1:(i₁,j₁) ≠ (i₁,j₃):=fun h=>hj₃ (congrArg Prod.snd h).symm
        have hne2:(i₂,j₁) ≠ (i₁,j₃):=fun h=>hi (congrArg Prod.fst h).symm
        simp [hne1,hne2,Ne.symm hi,hj₃.symm,hps]
    · obtain ⟨j₃,hj₃₁,hj₃₂⟩:=ex_j2 j₁ j₂
      refine ⟨(i₁,j₃),?_,?_,?_⟩
      · simp [hj₃₁]
      · simp [hi]
      · simp only [q59]
        have hne1:(i₁,j₁) ≠ (i₁,j₃):=fun h=>hj₃₁ (congrArg Prod.snd h).symm
        have hne2:(i₂,j₂) ≠ (i₁,j₃):=fun h=>hi (congrArg Prod.fst h).symm
        simp [hne1,hne2,Ne.symm hi,hj₃₂.symm,hps]
def q64 (k m:ℕ):Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  fun _ _=>1/((k:ℝ)*(m:ℝ))
def q65 (k m:ℕ):Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  fun a b=>(if a.1=b.1 then 1/(m:ℝ) else 0)-1/((k:ℝ)*(m:ℝ))
def q66 (k m:ℕ):Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  fun a b=>(if a.2=b.2 then 1/(k:ℝ) else 0)-1/((k:ℝ)*(m:ℝ))
def q67 (k m:ℕ):Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  fun a b=>(if a=b then (1:ℝ) else 0) -
    (if a.1=b.1 then 1/(m:ℝ) else 0) -
    (if a.2=b.2 then 1/(k:ℝ) else 0)+1/((k:ℝ)*(m:ℝ))
lemma q68 (k m:ℕ) (hk:1 ≤ k) (hm:1 ≤ m) (p r s:ℝ) :
    q59 k m p r s =
      (1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s) • q64 k m +
      (1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s) • q65 k m +
      (1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s) • q66 k m +
      (1-p-r+s) • q67 k m:=by
  have hk0:(k:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  have hm0:(m:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  have hk1:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by
    rw [Nat.cast_sub hk,Nat.cast_one]
  have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by
    rw [Nat.cast_sub hm,Nat.cast_one]
  ext a b
  simp only [q59,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    q64,q65,q66,q67,Nat.cast_mul,hk1,hm1]
  by_cases hab:a=b
  · subst hab
    simp only [↓reduceIte]
    field_simp [hk0,hm0];ring
  · by_cases h1:a.1=b.1
    · have h2:a.2 ≠ b.2:=fun h=>hab (Prod.ext h1 h)
      simp only [hab,↓reduceIte,h1,h2]
      field_simp [hk0,hm0];ring
    · by_cases h2:a.2=b.2
      · simp only [hab,↓reduceIte,h1,h2]
        field_simp [hk0,hm0];ring
      · simp only [hab,↓reduceIte,h1,h2]
        field_simp [hk0,hm0];ring
def rkR (k m:ℕ):Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  fun a b=>if a.1=b.1 then 1 else 0
def rkC (k m:ℕ):Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  fun a b=>if a.2=b.2 then 1 else 0
def rkJ (k m:ℕ):Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ :=
  fun _ _=>1
lemma q69 (k m:ℕ):rkR k m*rkR k m=(m:ℝ) • rkR k m:=by
  ext a b
  simp only [Matrix.mul_apply,rkR,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type]
  by_cases h:a.1=b.1
  · rw [if_pos h,mul_one]
    rw [Finset.sum_eq_single a.1]
    · simp [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    · intro i' _ hi';simp [Ne.symm hi']
    · intro hi;exact absurd (Finset.mem_univ a.1) hi
  · rw [if_neg h,mul_zero]
    refine Finset.sum_eq_zero fun i' _=>Finset.sum_eq_zero fun j' _=>?_
    by_cases h1:a.1=i'
    · subst h1;simp [h]
    · simp [h1]
lemma q70 (k m:ℕ):rkC k m*rkC k m=(k:ℝ) • rkC k m:=by
  ext a b
  simp only [Matrix.mul_apply,rkC,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  by_cases h:a.2=b.2
  · rw [if_pos h,mul_one]
    rw [Finset.sum_eq_single a.2]
    · simp [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    · intro j' _ hj';simp [Ne.symm hj']
    · intro hj;exact absurd (Finset.mem_univ a.2) hj
  · rw [if_neg h,mul_zero]
    refine Finset.sum_eq_zero fun j' _=>Finset.sum_eq_zero fun i' _=>?_
    by_cases h2:a.2=j'
    · subst h2;simp [h]
    · simp [h2]
lemma q71 (k m:ℕ):rkR k m*rkC k m=rkJ k m:=by
  ext a b
  simp only [Matrix.mul_apply,rkR,rkC,rkJ,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · rw [Finset.sum_eq_single b.2]
    · simp
    · intro j' _ hj';simp [hj']
    · intro hj;exact absurd (Finset.mem_univ b.2) hj
  · intro i' _ hi';simp [Ne.symm hi']
  · intro hi;exact absurd (Finset.mem_univ a.1) hi
lemma q72 (k m:ℕ):rkC k m*rkR k m=rkJ k m:=by
  ext a b
  simp only [Matrix.mul_apply,rkR,rkC,rkJ,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b.1]
  · rw [Finset.sum_eq_single a.2]
    · simp
    · intro j' _ hj';simp [Ne.symm hj']
    · intro hj;exact absurd (Finset.mem_univ a.2) hj
  · intro i' _ hi';simp [hi']
  · intro hi;exact absurd (Finset.mem_univ b.1) hi
lemma q73 (k m:ℕ):rkR k m*rkJ k m=(m:ℝ) • rkJ k m:=by
  ext a b
  simp only [Matrix.mul_apply,rkR,rkJ,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,mul_one]
  rw [Finset.sum_eq_single a.1]
  · simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  · intro i' _ hi';simp [Ne.symm hi']
  · intro hi;exact absurd (Finset.mem_univ a.1) hi
lemma q74 (k m:ℕ):rkJ k m*rkR k m=(m:ℝ) • rkJ k m:=by
  ext a b
  simp only [Matrix.mul_apply,rkR,rkJ,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,one_mul]
  rw [Finset.sum_eq_single b.1]
  · simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  · intro i' _ hi';simp [hi']
  · intro hi;exact absurd (Finset.mem_univ b.1) hi
lemma q75 (k m:ℕ):rkC k m*rkJ k m=(k:ℝ) • rkJ k m:=by
  ext a b
  simp only [Matrix.mul_apply,rkC,rkJ,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,mul_one]
  rw [Finset.sum_comm,Finset.sum_eq_single a.2]
  · simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  · intro j' _ hj';simp [Ne.symm hj']
  · intro hj;exact absurd (Finset.mem_univ a.2) hj
lemma q76 (k m:ℕ):rkJ k m*rkC k m=(k:ℝ) • rkJ k m:=by
  ext a b
  simp only [Matrix.mul_apply,rkC,rkJ,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,one_mul]
  rw [Finset.sum_comm,Finset.sum_eq_single b.2]
  · simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  · intro j' _ hj';simp [hj']
  · intro hj;exact absurd (Finset.mem_univ b.2) hj
lemma q77 (k m:ℕ):rkJ k m*rkJ k m=((k:ℝ)*(m:ℝ)) • rkJ k m:=by
  ext a b
  simp only [Matrix.mul_apply,rkJ,Matrix.smul_apply,smul_eq_mul,mul_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast;rfl
lemma q78 (k m:ℕ) :
    q64 k m=(1/((k:ℝ)*(m:ℝ))) • rkJ k m ∧
    q65 k m=(1/(m:ℝ)) • rkR k m-(1/((k:ℝ)*(m:ℝ))) • rkJ k m ∧
    q66 k m=(1/(k:ℝ)) • rkC k m-(1/((k:ℝ)*(m:ℝ))) • rkJ k m ∧
    q67 k m=(1:Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ) -
      (1/(m:ℝ)) • rkR k m-(1/(k:ℝ)) • rkC k m+(1/((k:ℝ)*(m:ℝ))) • rkJ k m:=by
  refine ⟨?_,?_,?_,?_⟩ <;> ext a b <;>
    simp [q64,q65,q66,q67,rkR,rkC,rkJ,Matrix.one_apply]
lemma q79 (k m:ℕ) (hk:1 ≤ k) (hm:1 ≤ m) (p r s:ℝ) :
    let σ:=1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s
    let A:=1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s
    let B:=1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s
    let D:=1-p-r+s
    ∀ a b:Fin k × Fin m,
      (q59 k m p r s*q59 k m p r s) a b - σ ^ 2/((k:ℝ)*(m:ℝ)) =
        (A ^ 2 • q65 k m+B ^ 2 • q66 k m+D ^ 2 • q67 k m) a b:=by
  intro σ A B D a b
  have hk0:(k:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  have hm0:(m:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  have hK:=q68 k m hk hm p r s
  rcases q78 k m with ⟨h0,hA,hB,hD⟩
  have hK_rk:q59 k m p r s =
      D • (1:Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ) +
      (p-s) • rkR k m+(r-s) • rkC k m+s • rkJ k m:=by
    have hk1:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw [Nat.cast_sub hk,Nat.cast_one]
    have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub hm,Nat.cast_one]
    ext x y
    simp only [q59,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,rkR,rkC,rkJ,
      smul_eq_mul,D]
    by_cases hxy:x=y
    · subst hxy;simp;ring
    · by_cases h1:x.1=y.1
      · have h2:x.2 ≠ y.2:=fun h=>hxy (Prod.ext h1 h)
        simp [hxy,h1,h2];try ring
      · by_cases h2:x.2=y.2
        · simp [hxy,h1,h2];try ring
        · simp [hxy,h1,h2];try ring
  have hmul:q59 k m p r s*q59 k m p r s =
      (D ^ 2) • (1:Matrix (Fin k × Fin m) (Fin k × Fin m) ℝ) +
      ((A ^ 2-D ^ 2)/(m:ℝ)) • rkR k m +
      ((B ^ 2-D ^ 2)/(k:ℝ)) • rkC k m +
      ((σ ^ 2-A ^ 2-B ^ 2+D ^ 2)/((k:ℝ)*(m:ℝ))) • rkJ k m:=by
    rw [hK_rk]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,q69,q70,q71,q72,
      q73,q74,q75,q76,q77,smul_smul]
    have hA_def:A=D+(m:ℝ)*(p-s):=by
      have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub hm,Nat.cast_one]
      dsimp [A,D];rw [hm1];ring
    have hB_def:B=D+(k:ℝ)*(r-s):=by
      have hk1:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw [Nat.cast_sub hk,Nat.cast_one]
      dsimp [B,D];rw [hk1];ring
    have hsig_def : σ=D+(m:ℝ)*(p-s)+(k:ℝ)*(r-s)+(k:ℝ)*(m:ℝ)*s:=by
      have hk1:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw [Nat.cast_sub hk,Nat.cast_one]
      have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub hm,Nat.cast_one]
      dsimp [σ,D];rw [Nat.cast_mul,hk1,hm1];ring
    ext x y
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hA_def,hB_def,hsig_def]
    field_simp [hk0,hm0]
    ring
  rw [hmul,hA,hB,hD]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,rkJ]
  field_simp [hk0,hm0]
  ring
lemma q80 (k m:ℕ) (hk:1 ≤ k) (hm:1 ≤ m) (p r s:ℝ)
    (hsig:1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s ≠ 0)
    (hA:1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s ≠ 0)
    (hB:1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s ≠ 0)
    (hD:1-p-r+s ≠ 0)
    (v:Fin k × Fin m→ℝ) (hv:(q59 k m p r s).mulVec v=0):v=0:=by
  let R:Fin k→ℝ:=fun i=>∑ j:Fin m,v (i,j)
  let C:Fin m→ℝ:=fun j=>∑ i:Fin k,v (i,j)
  let T:ℝ:=∑ i:Fin k,R i
  have hk1:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw [Nat.cast_sub hk,Nat.cast_one]
  have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub hm,Nat.cast_one]
  have hT_eq:T=∑ j:Fin m,C j:=by
    dsimp [T,R,C];rw [Finset.sum_comm]
  have hmul_eq : ∀ i j,((q59 k m p r s).mulVec v) (i,j) =
      (1-p-r+s)*v (i,j)+(p-s)*R i+(r-s)*C j+s*T:=by
    intro i j
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
    have hsplit : ∀ i' j',q59 k m p r s (i,j) (i',j') =
        (if i'=i∧j'=j then 1-p-r+s else 0) +
        (if i'=i then p-s else 0) +
        (if j'=j then r-s else 0)+s:=by
      intro i' j'
      simp only [q59]
      by_cases hi:i'=i <;> by_cases hj:j'=j
      · have hij:(i,j)=(i',j'):=Prod.ext hi.symm hj.symm
        simp only [if_pos hij,if_pos (And.intro hi hj),if_pos hi,if_pos hj];ring
      · have hij:(i,j) ≠ (i',j'):=fun h=>hj (congrArg Prod.snd h).symm
        have hpair : ¬ (i'=i∧j'=j):=fun h=>hj h.2
        simp only [if_neg hij,if_pos hi.symm,if_pos hi,if_neg hj,if_neg hpair];ring
      · have hij:(i,j) ≠ (i',j'):=fun h=>hi (congrArg Prod.fst h).symm
        have hpair : ¬ (i'=i∧j'=j):=fun h=>hi h.1
        simp only [if_neg hij,if_neg (Ne.symm hi),if_pos hj.symm,if_neg hi,if_pos hj,if_neg hpair];ring
      · have hij:(i,j) ≠ (i',j'):=fun h=>hi (congrArg Prod.fst h).symm
        have hpair : ¬ (i'=i∧j'=j):=fun h=>hi h.1
        simp only [if_neg hij,if_neg (Ne.symm hi),if_neg (Ne.symm hj),if_neg hi,if_neg hj,if_neg hpair];ring
    simp_rw [hsplit,add_mul,Finset.sum_add_distrib]
    have t1 : ∑ i' : Fin k,∑ j' : Fin m,(if i'=i∧j'=j then 1-p-r+s else 0)*v (i',j') =
        (1-p-r+s)*v (i,j):=by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj';simp [hj']
        · intro hj;exact absurd (Finset.mem_univ j) hj
      · intro i' _ hi';simp [hi']
      · intro hi;exact absurd (Finset.mem_univ i) hi
    have t2 : ∑ i' : Fin k,∑ j' : Fin m,(if i'=i then p-s else 0)*v (i',j')=(p-s)*R i:=by
      rw [Finset.sum_eq_single i]
      · simp [R,Finset.mul_sum]
      · intro i' _ hi';simp [hi']
      · intro hi;exact absurd (Finset.mem_univ i) hi
    have t3 : ∑ i' : Fin k,∑ j' : Fin m,(if j'=j then r-s else 0)*v (i',j')=(r-s)*C j:=by
      rw [Finset.sum_comm,Finset.sum_eq_single j]
      · simp [C,Finset.mul_sum]
      · intro j' _ hj';simp [hj']
      · intro hj;exact absurd (Finset.mem_univ j) hj
    have t4 : ∑ i' : Fin k,∑ j' : Fin m,s*v (i',j')=s*T:=by
      simp [T,R,Finset.mul_sum]
    rw [t1,t2,t3,t4]
    ring
  have hzero : ∀ i j,(1-p-r+s)*v (i,j)+(p-s)*R i+(r-s)*C j+s*T=0:=by
    intro i j
    rw [← hmul_eq i j]
    exact congr_fun hv (i,j)
  have hrow0 : ∀ i:Fin k,
      (1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s)*R i +
      ((r-s)+(m:ℝ)*s)*T=0:=by
    intro i
    have hsumj : ∑ j:Fin m,((1-p-r+s)*v (i,j)+(p-s)*R i+(r-s)*C j+s*T)=0 :=
      Finset.sum_eq_zero fun j _=>hzero i j
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsumj
    have hCsum : ∑ j:Fin m,C j=T:=hT_eq.symm
    have hRdef : ∑ j:Fin m,v (i,j)=R i:=rfl
    rw [hRdef,hCsum] at hsumj
    rw [hm1]
    linarith
  have hT0:T=0:=by
    have hsumi:=Finset.sum_eq_zero fun i (_:i ∈ Finset.univ)=>hrow0 i
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsumi
    have hRT : ∑ i:Fin k,R i=T:=rfl
    rw [hRT] at hsumi
    have hfac:(1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s)*T=0:=by
      rw [Nat.cast_mul,hk1,hm1] at hsig ⊢
      rw [hm1] at hsumi
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left hsig
  have hR0 : ∀ i:Fin k,R i=0:=by
    intro i
    have hi:=hrow0 i
    rw [hT0,mul_zero,add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left hA
  have hC0 : ∀ j:Fin m,C j=0:=by
    intro j
    have hsumi : ∑ i:Fin k,((1-p-r+s)*v (i,j)+(p-s)*R i+(r-s)*C j+s*T)=0 :=
      Finset.sum_eq_zero fun i _=>hzero i j
    simp only [Finset.sum_add_distrib,hR0,mul_zero,hT0,add_zero,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsumi
    have hCdef : ∑ i:Fin k,v (i,j)=C j:=rfl
    rw [hCdef] at hsumi
    have hfac:(1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s)*C j=0:=by
      rw [hk1];linarith
    exact (mul_eq_zero.mp hfac).resolve_left hB
  ext ⟨i,j⟩
  have hij:=hzero i j
  rw [hR0 i,hC0 j,hT0,mul_zero,mul_zero,mul_zero,add_zero,add_zero,add_zero] at hij
  exact (mul_eq_zero.mp hij).resolve_left hD
lemma q81 (k m:ℕ) (hk:1 ≤ k) (hm:1 ≤ m) (p r s:ℝ) (a:Fin k × Fin m) :
    ∑ b:Fin k × Fin m,q59 k m p r s a b =
      1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s:=by
  rw [Fintype.sum_prod_type]
  have hf_eq : ∀ i' : Fin k,(∑ j' : Fin m,q59 k m p r s a (i',j')) =
      if i'=a.1 then 1+((m-1:ℕ):ℝ)*p else r+((m-1:ℕ):ℝ)*s:=by
    intro i'
    let f:Fin m→ℝ:=fun j'=>q59 k m p r s a (i',j')
    change (∑ j' : Fin m,f j')=_
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a.2)]
    by_cases hi:i'=a.1
    · subst hi
      rw [if_pos rfl]
      have h1:f a.2=1:=by simp [f,q59]
      have hrest : ∑ j' ∈ Finset.univ.erase a.2,f j'=((m-1:ℕ):ℝ)*p:=by
        have hc : ∀ j' ∈ Finset.univ.erase a.2,f j'=p:=by
          intro j' hj'
          have hjne:j' ≠ a.2:=(Finset.mem_erase.mp hj').1
          have hne:a ≠ (a.1,j'):=fun h=>hjne (congrArg Prod.snd h).symm
          simp [f,q59,hne]
        rw [Finset.sum_congr rfl hc,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ a.2),
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [h1,hrest]
    · rw [if_neg hi]
      have hne1:a ≠ (i',a.2):=fun h=>hi (congrArg Prod.fst h).symm
      have h1:f a.2=r:=by
        simp [f,q59,hne1,Ne.symm hi]
      have hrest : ∑ j' ∈ Finset.univ.erase a.2,f j'=((m-1:ℕ):ℝ)*s:=by
        have hc : ∀ j' ∈ Finset.univ.erase a.2,f j'=s:=by
          intro j' hj'
          have hjne:j' ≠ a.2:=(Finset.mem_erase.mp hj').1
          have hne:a ≠ (i',j'):=fun h=>hi (congrArg Prod.fst h).symm
          simp [f,q59,hne,Ne.symm hi,hjne.symm]
        rw [Finset.sum_congr rfl hc,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ a.2),
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [h1,hrest]
  simp_rw [hf_eq]
  let g:Fin k→ℝ:=fun i'=>if i'=a.1 then 1+((m-1:ℕ):ℝ)*p else r+((m-1:ℕ):ℝ)*s
  change (∑ i' : Fin k,g i')=_
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a.1)]
  have hg0:g a.1=1+((m-1:ℕ):ℝ)*p:=by simp [g]
  have hrest : ∑ i' ∈ Finset.univ.erase a.1,g i' =
      ((k-1:ℕ):ℝ)*(r+((m-1:ℕ):ℝ)*s):=by
    have hc : ∀ i' ∈ Finset.univ.erase a.1,g i'=r+((m-1:ℕ):ℝ)*s:=by
      intro i' hi';simp [g,(Finset.mem_erase.mp hi').1]
    rw [Finset.sum_congr rfl hc,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ a.1),
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hg0,hrest,Nat.cast_mul]
  ring
lemma q82 (k m:ℕ) (hk:2 ≤ k) (hm:3 ≤ m) (p r s c:ℝ)
    (hp:1 < p∧p < 2) (hr:1 < r∧r < 2) (hs:1 < s∧s < 2) (hc:0 < c)
    (hps:p ≠ s) (hrs:r ≠ s)
    (hsig:1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s ≠ 0)
    (hA:1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s ≠ 0)
    (hB:1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s ≠ 0)
    (hD:1-p-r+s ≠ 0)
    (heq0:2+((m-1:ℕ):ℝ)*(3*p-p ^ 3)+((k-1:ℕ):ℝ)*(3*r-r ^ 3) +
      (((k-1)*(m-1):ℕ):ℝ)*(3*s-s ^ 3)=0)
    (heqA:2+((m-1:ℕ):ℝ)*(3*p-p ^ 3)-(3*r-r ^ 3) -
      ((m-1:ℕ):ℝ)*(3*s-s ^ 3)-2*c*(1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s) ^ 2=0)
    (heqB:2-(3*p-p ^ 3)+((k-1:ℕ):ℝ)*(3*r-r ^ 3) -
      ((k-1:ℕ):ℝ)*(3*s-s ^ 3)-2*c*(1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s) ^ 2=0)
    (heqD:2-(3*p-p ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3)-2*c*(1-p-r+s) ^ 2=0) :
    ∃ K:ShapeMatrix (k*m-1),
      HasRegularMorley K∧NoReflection K:=by
  have hkm:6 ≤ k*m:=by nlinarith
  have hn1:k*m-1+1=k*m:=by omega
  let e:Fin (k*m-1+1) ≃ Fin k × Fin m:=(finCongr hn1).trans finProdFinEquiv.symm
  let K:=q59 k m p r s
  let d:Fin k × Fin m→ℝ:=fun _=>Real.sqrt c/2
  let Svec:Fin k × Fin m→ℝ:=fun _=>1
  refine ⟨fun i j=>K (e i) (e j),?_,?_⟩
  · refine q41 e K d Svec
      (q60 k m p r s)
      (q61 k m p r s)
      (q62 k m p r s hp hr hs)
      (fun _=>div_pos (Real.sqrt_pos.mpr hc) (by norm_num))
      (fun _=>by norm_num)
      (q80 k m (by omega) (by omega) p r s hsig hA hB hD)
      ?_ ?_
    · intro a b
      have hcard:((Fintype.card (Fin k × Fin m):ℕ):ℝ)=(k:ℝ)*(m:ℝ):=by
        simp [Fintype.card_prod]
      have hd2:(4:ℝ)*(Real.sqrt c/2) ^ 2=c:=by
        rw [div_pow,Real.sq_sqrt hc.le];ring
      have hrow : ∀ x:Fin k × Fin m,∑ y:Fin k × Fin m,K x y =
          1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s :=
        fun x=>q81 k m (by omega) (by omega) p r s x
      have hcol : ∀ y:Fin k × Fin m,∑ x:Fin k × Fin m,K x y =
          1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s:=by
        intro y
        have hs:(∑ x:Fin k × Fin m,K x y)=∑ x:Fin k × Fin m,K y x :=
          Finset.sum_congr rfl fun x _=>q60 k m p r s x y
        rw [hs]
        exact hrow y
      have hsum_eq:4*(∑ x:Fin k × Fin m,d x ^ 2*K a x*K x b -
          (∑ x:Fin k × Fin m,d x*K a x)*(∑ y:Fin k × Fin m,d y*K y b) /
            ((Fintype.card (Fin k × Fin m):ℕ):ℝ)) =
          c*((K*K) a b-(1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s) ^ 2 /
            ((k:ℝ)*(m:ℝ))):=by
        simp_rw [d,← Finset.mul_sum,mul_assoc]
        have hKK : ∑ x:Fin k × Fin m,(Real.sqrt c/2) ^ 2*(K a x*K x b) =
            (Real.sqrt c/2) ^ 2*(K*K) a b:=by
          rw [← Finset.mul_sum];rfl
        rw [hKK,hrow a,hcol b,hcard]
        have hsq:=Real.sq_sqrt hc.le
        field_simp [show (k:ℝ)*(m:ℝ) ≠ 0 by positivity]
        rw [show Real.sqrt c ^ 2=c from Real.sq_sqrt hc.le]
        ring
      rw [hsum_eq,q79 k m (by omega) (by omega) p r s a b]
      have hnG:(3*K a b-(K a b) ^ 3)/2 =
          q59 k m ((3*p-p ^ 3)/2) ((3*r-r ^ 3)/2) ((3*s-s ^ 3)/2) a b:=by
        simp only [K,q59]
        split_ifs <;> ring
      rw [hnG,q68 k m (by omega) (by omega)]
      have hc0:1+((m-1:ℕ):ℝ)*((3*p-p ^ 3)/2)+((k-1:ℕ):ℝ)*((3*r-r ^ 3)/2) +
          (((k-1)*(m-1):ℕ):ℝ)*((3*s-s ^ 3)/2)=0:=by linarith
      have hcA:1+((m-1:ℕ):ℝ)*((3*p-p ^ 3)/2)-(3*r-r ^ 3)/2 -
          ((m-1:ℕ):ℝ)*((3*s-s ^ 3)/2) =
          c*(1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s) ^ 2:=by linarith
      have hcB:1-(3*p-p ^ 3)/2+((k-1:ℕ):ℝ)*((3*r-r ^ 3)/2) -
          ((k-1:ℕ):ℝ)*((3*s-s ^ 3)/2) =
          c*(1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s) ^ 2:=by linarith
      have hcD:1-(3*p-p ^ 3)/2-(3*r-r ^ 3)/2+(3*s-s ^ 3)/2 =
          c*(1-p-r+s) ^ 2:=by linarith
      rw [hc0,hcA,hcB,hcD]
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,zero_mul,zero_add]
      ring
    · intro a
      have hnG : ∀ b,(3*K a b-(K a b) ^ 3)/2 =
          q59 k m ((3*p-p ^ 3)/2) ((3*r-r ^ 3)/2) ((3*s-s ^ 3)/2) a b:=by
        intro b;simp only [K,q59];split_ifs <;> ring
      simp_rw [hnG,Svec,mul_one,q81 k m (by omega) (by omega)]
      linarith
  · exact q42 e K (q63 k m hk hm p r s hps hrs)
lemma q83 (m:ℕ) (hm:3 ≤ m) (s q r b:ℝ)
    (hp:1 < s+q/m∧s+q/m < 2) (hr:1 < r∧r < 2) (hs:1 < s∧s < 2)
    (hb:0 < b) (hq:q < 0) (hrs:r < s)
    (hA:1+((m-1:ℕ):ℝ)*(s+q/m)-r-((m-1:ℕ):ℝ)*s ≠ 0)
    (hB:1-(s+q/m)+r-s ≠ 0)
    (hD:1-(s+q/m)-r+s ≠ 0)
    (hf0:(1/(m:ℝ))*(2+(3*r-r ^ 3))+(1-1/(m:ℝ))*((3*(s+q/m)-(s+q/m) ^ 3)+(3*s-s ^ 3))=0)
    (hf1:b ^ 2*(3-(s+q/m) ^ 2-(s+q/m)*s-s ^ 2)-(2+1/(m:ℝ))*(2*(1-r)+(1-2*(1/(m:ℝ)))*q)=0)
    (hf2:b ^ 2*(3-r ^ 2-r*s-s ^ 2)-2*(2+1/(m:ℝ))*(1-(s+q/m))=0)
    (hf3:b ^ 2*(2-(3*(s+q/m)-(s+q/m) ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3))-(2+1/(m:ℝ))*(1-(s+q/m)-r+s) ^ 2=0) :
    ∃ K:ShapeMatrix (2*m-1),
      HasRegularMorley K∧NoReflection K:=by
  have hm0:(m:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ m),Nat.cast_one]
  let p:=s+q/m
  let c:=(2+1/(m:ℝ))/(2*b ^ 2)
  have hps:p ≠ s:=by
    intro h
    have:q/m=0:=by linarith
    exact hq.ne ((div_eq_zero_iff.mp this).resolve_right hm0)
  have hsig_pos:0 < 1+((m-1:ℕ):ℝ)*p+((2-1:ℕ):ℝ)*r+(((2-1)*(m-1):ℕ):ℝ)*s:=by
    have hp0:0 < p:=by linarith [hp.1]
    have hr0:0 < r:=by linarith [hr.1]
    have hs0:0 < s:=by linarith [hs.1]
    positivity
  have hB' : 1-p+((2-1:ℕ):ℝ)*r-((2-1:ℕ):ℝ)*s ≠ 0:=by simpa using hB
  refine q82 2 m le_rfl hm p r s c hp hr hs (by positivity) hps hrs.ne hsig_pos.ne' hA hB' hD ?_ ?_ ?_ ?_
  · rw [show ((2-1:ℕ):ℝ)=1 by norm_num,show (((2-1)*(m-1):ℕ):ℝ)=(m:ℝ)-1 by simp [hm1],hm1]
    have hmul:(m:ℝ)*((1/(m:ℝ))*(2+(3*r-r ^ 3)) +
        (1-1/(m:ℝ))*((3*p-p ^ 3)+(3*s-s ^ 3)))=0:=by
      simpa [p,mul_zero] using congrArg (fun x=>(m:ℝ)*x) hf0
    have hmul' : (2+(3*r-r ^ 3))+((m:ℝ)-1)*((3*p-p ^ 3)+(3*s-s ^ 3))=0:=by
      calc
        (2+(3*r-r ^ 3))+((m:ℝ)-1)*((3*p-p ^ 3)+(3*s-s ^ 3))
          = (m:ℝ)*((1/(m:ℝ))*(2+(3*r-r ^ 3)) +
              (1-1/(m:ℝ))*((3*p-p ^ 3)+(3*s-s ^ 3))):=by
            field_simp [hm0];try ring
        _=0:=hmul
    linarith
  · have heqD' : 2-(3*p-p ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3)-2*c*(1-p-r+s) ^ 2=0:=by
      have hsub:=congrArg (fun x=>x/b ^ 2) hf3
      simp only [zero_div] at hsub
      have hb2:b ^ 2 ≠ 0:=pow_ne_zero 2 hb.ne'
      dsimp [c,p] at hsub ⊢
      field_simp [hb2,hm0] at hsub ⊢
      linarith
    have hdiff1:(3*p-p ^ 3)-(3*s-s ^ 3)=(p-s)*(3-p ^ 2-p*s-s ^ 2):=by ring
    have heq1' : (m:ℝ)*((3*p-p ^ 3)-(3*s-s ^ 3)) =
        2*c*((1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s) ^ 2-(1-p-r+s) ^ 2):=by
      have hid1:(1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s) ^ 2-(1-p-r+s) ^ 2 =
          ((m:ℝ)*(p-s))*(2*(1-r)+((m:ℝ)-2)*(p-s)):=by
        rw [hm1];ring
      rw [hdiff1,hid1]
      have hpms:p-s=q/(m:ℝ):=by dsimp [p];ring
      have hf1' : b ^ 2*(3-p ^ 2-p*s-s ^ 2) =
          (2+1/(m:ℝ))*(2*(1-r)+(1-2*(1/(m:ℝ)))*q):=by linarith [hf1]
      have hb2:b ^ 2 ≠ 0:=pow_ne_zero 2 hb.ne'
      dsimp [c]
      calc
        (m:ℝ)*((p-s)*(3-p ^ 2-p*s-s ^ 2))
          = q*(b ^ 2*(3-p ^ 2-p*s-s ^ 2))/b ^ 2:=by
            rw [hpms];field_simp [hm0,hb2]
        _=q*((2+1/(m:ℝ))*(2*(1-r)+(1-2*(1/(m:ℝ)))*q))/b ^ 2:=by
            rw [hf1']
        _=2*((2+1/(m:ℝ))/(2*b ^ 2)) *
              ((m:ℝ)*(p-s)*(2*(1-r)+((m:ℝ)-2)*(p-s))):=by
            rw [hpms];field_simp [hm0,hb2];try ring
    rw [hm1] at heq1' ⊢
    linear_combination heqD'+heq1'
  · have heqD' : 2-(3*p-p ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3)-2*c*(1-p-r+s) ^ 2=0:=by
      have hsub:=congrArg (fun x=>x/b ^ 2) hf3
      simp only [zero_div] at hsub
      have hb2:b ^ 2 ≠ 0:=pow_ne_zero 2 hb.ne'
      dsimp [c,p] at hsub ⊢
      field_simp [hb2,hm0] at hsub ⊢
      linarith
    have hdiff2:(3*r-r ^ 3)-(3*s-s ^ 3)=(r-s)*(3-r ^ 2-r*s-s ^ 2):=by ring
    have heq2' : 2*((3*r-r ^ 3)-(3*s-s ^ 3)) =
        2*c*((1-p+r-s) ^ 2-(1-p-r+s) ^ 2):=by
      have hid2:(1-p+r-s) ^ 2-(1-p-r+s) ^ 2=4*(r-s)*(1-p):=by ring
      rw [hdiff2,hid2]
      have hf2' : b ^ 2*(3-r ^ 2-r*s-s ^ 2)=2*(2+1/(m:ℝ))*(1-p):=by linarith [hf2]
      have hb2:b ^ 2 ≠ 0:=pow_ne_zero 2 hb.ne'
      dsimp [c]
      calc
        2*((r-s)*(3-r ^ 2-r*s-s ^ 2))
          = 2*(r-s)*(b ^ 2*(3-r ^ 2-r*s-s ^ 2))/b ^ 2:=by
            field_simp [hb2]
        _=2*(r-s)*(2*(2+1/(m:ℝ))*(1-p))/b ^ 2:=by rw [hf2']
        _=2*((2+1/(m:ℝ))/(2*b ^ 2))*(4*(r-s)*(1-p)):=by
            field_simp [hm0,hb2];ring
    rw [show ((2-1:ℕ):ℝ)=1 by norm_num]
    linear_combination heqD'+heq2'
  · have hsub:=congrArg (fun x=>x/b ^ 2) hf3
    simp only [zero_div] at hsub
    have hb2:b ^ 2 ≠ 0:=pow_ne_zero 2 hb.ne'
    dsimp [c,p] at hsub ⊢
    field_simp [hb2,hm0] at hsub ⊢
    linarith
def q84 (k m S Sc RInt:Nat) (x:List Int) (C:List (List Int)):Bool :=
  let p:=jVar 0 (x.getD 0 0) 0 4 S
  let r:=jVar 1 (x.getD 1 0) 0 4 S
  let s:=jVar 2 (x.getD 2 0) 0 4 S
  let c:=jVar 3 (x.getD 3 0) 0 4 S
  let one:=q19 (S:Int) 4
  let two:=q19 (2*S:Int) 4
  let fj:=fun z:Jet=>jSub (q21 3 z) (jMul (jMul z z S 0 RInt) z S 0 RInt)
  let fp:=fj p;let fr:=fj r;let fs:=fj s
  let A:=jSub (jSub (jAdd one (q21 ((m-1:Nat):Int) p)) r) (q21 ((m-1:Nat):Int) s)
  let B:=jSub (jAdd (jSub one p) (q21 ((k-1:Nat):Int) r)) (q21 ((k-1:Nat):Int) s)
  let D:=jAdd (jSub (jSub one p) r) s
  let sig:=jAdd (jAdd one (q21 ((m-1:Nat):Int) p))
    (jAdd (q21 ((k-1:Nat):Int) r) (q21 (((k-1)*(m-1):Nat):Int) s))
  let jets:=[
    jAdd (jAdd two (q21 ((m-1:Nat):Int) fp))
      (jAdd (q21 ((k-1:Nat):Int) fr) (q21 (((k-1)*(m-1):Nat):Int) fs)),
    jSub (jSub (jSub (jAdd two (q21 ((m-1:Nat):Int) fp)) fr) (q21 ((m-1:Nat):Int) fs))
      (q21 2 (jMul c (jMul A A S 0 RInt) S 0 RInt)),
    jSub (jSub (jAdd (jSub two fp) (q21 ((k-1:Nat):Int) fr)) (q21 ((k-1:Nat):Int) fs))
      (q21 2 (jMul c (jMul B B S 0 RInt) S 0 RInt)),
    jSub (jAdd (jSub (jSub two fp) fr) fs) (q21 2 (jMul c (jMul D D S 0 RInt) S 0 RInt))
  ]
  decide (2 ≤ k) && decide (3 ≤ m) && decide (0 < S) &&
  q25 4 S Sc 0 RInt C jets &&
  decide ((S:Int)+(q43 S 0 RInt p:Int) < p.val) && decide (p.val+(q43 S 0 RInt p:Int) < 2*(S:Int)) &&
  decide ((S:Int)+(q43 S 0 RInt r:Int) < r.val) && decide (r.val+(q43 S 0 RInt r:Int) < 2*(S:Int)) &&
  decide ((S:Int)+(q43 S 0 RInt s:Int) < s.val) && decide (s.val+(q43 S 0 RInt s:Int) < 2*(S:Int)) &&
  decide ((q43 S 0 RInt c:Int) < c.val) &&
  decide (q43 S 0 RInt (jSub p s) < (jSub p s).val.natAbs) &&
  decide (q43 S 0 RInt (jSub r s) < (jSub r s).val.natAbs) &&
  decide (q43 S 0 RInt sig < sig.val.natAbs) &&
  decide (q43 S 0 RInt A < A.val.natAbs) &&
  decide (q43 S 0 RInt B < B.val.natAbs) &&
  decide (q43 S 0 RInt D < D.val.natAbs)
lemma q85 (k m S Sc RInt:Nat) (x:List Int) (C:List (List Int))
    (hchk:q84 k m S Sc RInt x C=true) :
    ∃ K:ShapeMatrix (k*m-1),
      HasRegularMorley K∧NoReflection K:=by
  dsimp [q84] at hchk
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hchk
  rcases hchk with ⟨hk,hm,hS,hban,hp1,hp2,hr1,hr2,hs1,hs2,hc1,hps,hrs,hsig,hA,hB,hD⟩
  have hSpos:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  let jp:=jVar 0 (x.getD 0 0) 0 4 S
  let jr:=jVar 1 (x.getD 1 0) 0 4 S
  let js:=jVar 2 (x.getD 2 0) 0 4 S
  let jc:=jVar 3 (x.getD 3 0) 0 4 S
  let fp_fn:ℝ→(Fin 4→ℝ)→ℝ:=fun _ u=>(x.getD 0 0:ℝ)/S+u 0
  let fr_fn:ℝ→(Fin 4→ℝ)→ℝ:=fun _ u=>(x.getD 1 0:ℝ)/S+u 1
  let fs_fn:ℝ→(Fin 4→ℝ)→ℝ:=fun _ u=>(x.getD 2 0:ℝ)/S+u 2
  let fc_fn:ℝ→(Fin 4→ℝ)→ℝ:=fun _ u=>(x.getD 3 0:ℝ)/S+u 3
  have hvp:q56 S 0 RInt jp fp_fn:=by
    simpa [fp_fn,jp] using q28 (m:=4) (hInt:=0) (RInt:=RInt) hS 0 (x.getD 0 0) 0
  have hvr:q56 S 0 RInt jr fr_fn:=by
    simpa [fr_fn,jr] using q28 (m:=4) (hInt:=0) (RInt:=RInt) hS 1 (x.getD 1 0) 0
  have hvs:q56 S 0 RInt js fs_fn:=by
    simpa [fs_fn,js] using q28 (m:=4) (hInt:=0) (RInt:=RInt) hS 2 (x.getD 2 0) 0
  have hvc:q56 S 0 RInt jc fc_fn:=by
    simpa [fc_fn,jc] using q28 (m:=4) (hInt:=0) (RInt:=RInt) hS 3 (x.getD 3 0) 0
  have hv1:q56 (m:=4) S 0 RInt (q19 (S:Int) 4) (fun _ _=>(1:ℝ)):=by
    have hv:=q26 (m:=4) (S:=S) (hInt:=0) (RInt:=RInt) (S:Int)
    simpa [hSpos.ne'] using hv
  have hv2:q56 (m:=4) S 0 RInt (q19 (2*(S:Int)) 4) (fun _ _=>(2:ℝ)):=by
    convert q26 (m:=4) (S:=S) (hInt:=0) (RInt:=RInt) (2*(S:Int))
    push_cast;field_simp [hSpos.ne']
  have hvfp:=q48 hS jp hvp
  have hvfr:=q48 hS jr hvr
  have hvfs:=q48 hS js hvs
  let jA:=jSub (jSub (jAdd (q19 (S:Int) 4) (q21 ((m-1:Nat):Int) jp)) jr) (q21 ((m-1:Nat):Int) js)
  let jB:=jSub (jAdd (jSub (q19 (S:Int) 4) jp) (q21 ((k-1:Nat):Int) jr)) (q21 ((k-1:Nat):Int) js)
  let jD:=jAdd (jSub (jSub (q19 (S:Int) 4) jp) jr) js
  let jsig:=jAdd (jAdd (q19 (S:Int) 4) (q21 ((m-1:Nat):Int) jp))
    (jAdd (q21 ((k-1:Nat):Int) jr) (q21 (((k-1)*(m-1):Nat):Int) js))
  have hvA:q56 S 0 RInt jA (fun δ u=>1+((m-1:ℕ):ℝ)*fp_fn δ u-fr_fn δ u-((m-1:ℕ):ℝ)*fs_fn δ u):=by
    have hv:=q32 (q32 (q31 hv1 (q33 ((m-1:Nat):Int) hvp)) hvr)
      (q33 ((m-1:Nat):Int) hvs)
    have hEq:(fun δ u=>1+(((m-1:Nat):Int):ℝ)*fp_fn δ u-fr_fn δ u-(((m-1:Nat):Int):ℝ)*fs_fn δ u) =
        fun δ u=>1+((m-1:ℕ):ℝ)*fp_fn δ u-fr_fn δ u-((m-1:ℕ):ℝ)*fs_fn δ u:=by
      funext δ u;push_cast;rfl
    rw [← hEq];exact hv
  have hvB:q56 S 0 RInt jB (fun δ u=>1-fp_fn δ u+((k-1:ℕ):ℝ)*fr_fn δ u-((k-1:ℕ):ℝ)*fs_fn δ u):=by
    have hv:=q32 (q31 (q32 hv1 hvp) (q33 ((k-1:Nat):Int) hvr))
      (q33 ((k-1:Nat):Int) hvs)
    have hEq:(fun δ u=>1-fp_fn δ u+(((k-1:Nat):Int):ℝ)*fr_fn δ u-(((k-1:Nat):Int):ℝ)*fs_fn δ u) =
        fun δ u=>1-fp_fn δ u+((k-1:ℕ):ℝ)*fr_fn δ u-((k-1:ℕ):ℝ)*fs_fn δ u:=by
      funext δ u;push_cast;rfl
    rw [← hEq];exact hv
  have hvD:q56 S 0 RInt jD (fun δ u=>1-fp_fn δ u-fr_fn δ u+fs_fn δ u) :=
    q31 (q32 (q32 hv1 hvp) hvr) hvs
  have hvsig:q56 S 0 RInt jsig (fun δ u =>
      1+((m-1:ℕ):ℝ)*fp_fn δ u+((k-1:ℕ):ℝ)*fr_fn δ u+(((k-1)*(m-1):ℕ):ℝ)*fs_fn δ u):=by
    have hv:=q31 (q31 hv1 (q33 ((m-1:Nat):Int) hvp))
      (q31 (q33 ((k-1:Nat):Int) hvr) (q33 (((k-1)*(m-1):Nat):Int) hvs))
    have hEq:(fun δ u=>1+(((m-1:Nat):Int):ℝ)*fp_fn δ u +
        ((((k-1:Nat):Int):ℝ)*fr_fn δ u+((((k-1)*(m-1):Nat):Int):ℝ)*fs_fn δ u)) =
        fun δ u=>1+((m-1:ℕ):ℝ)*fp_fn δ u+((k-1:ℕ):ℝ)*fr_fn δ u +
          (((k-1)*(m-1):ℕ):ℝ)*fs_fn δ u:=by
      funext δ u;push_cast;ring
    rw [← hEq];exact hv
  let F:ℝ→(Fin 4→ℝ)→(Fin 4→ℝ):=fun δ u i =>
    match i with
    | ⟨0,_⟩=>2+((m-1:ℕ):ℝ)*(3*fp_fn δ u-fp_fn δ u ^ 3) +
        ((k-1:ℕ):ℝ)*(3*fr_fn δ u-fr_fn δ u ^ 3) +
        (((k-1)*(m-1):ℕ):ℝ)*(3*fs_fn δ u-fs_fn δ u ^ 3)
    | ⟨1,_⟩=>2+((m-1:ℕ):ℝ)*(3*fp_fn δ u-fp_fn δ u ^ 3) -
        (3*fr_fn δ u-fr_fn δ u ^ 3)-((m-1:ℕ):ℝ)*(3*fs_fn δ u-fs_fn δ u ^ 3) -
        2*fc_fn δ u*(1+((m-1:ℕ):ℝ)*fp_fn δ u-fr_fn δ u-((m-1:ℕ):ℝ)*fs_fn δ u) ^ 2
    | ⟨2,_⟩=>2-(3*fp_fn δ u-fp_fn δ u ^ 3)+((k-1:ℕ):ℝ)*(3*fr_fn δ u-fr_fn δ u ^ 3) -
        ((k-1:ℕ):ℝ)*(3*fs_fn δ u-fs_fn δ u ^ 3) -
        2*fc_fn δ u*(1-fp_fn δ u+((k-1:ℕ):ℝ)*fr_fn δ u-((k-1:ℕ):ℝ)*fs_fn δ u) ^ 2
    | ⟨3,_⟩=>2-(3*fp_fn δ u-fp_fn δ u ^ 3)-(3*fr_fn δ u-fr_fn δ u ^ 3) +
        (3*fs_fn δ u-fs_fn δ u ^ 3)-2*fc_fn δ u*(1-fp_fn δ u-fr_fn δ u+fs_fn δ u) ^ 2
  let fj:=fun z:Jet=>jSub (q21 3 z) (jMul (jMul z z S 0 RInt) z S 0 RInt)
  let jfp:=fj jp;let jfr:=fj jr;let jfs:=fj js
  let jets:List Jet:=[
    jAdd (jAdd (q19 (2*S:Int) 4) (q21 ((m-1:Nat):Int) jfp))
      (jAdd (q21 ((k-1:Nat):Int) jfr) (q21 (((k-1)*(m-1):Nat):Int) jfs)),
    jSub (jSub (jSub (jAdd (q19 (2*S:Int) 4) (q21 ((m-1:Nat):Int) jfp)) jfr) (q21 ((m-1:Nat):Int) jfs))
      (q21 2 (jMul jc (jMul jA jA S 0 RInt) S 0 RInt)),
    jSub (jSub (jAdd (jSub (q19 (2*S:Int) 4) jfp) (q21 ((k-1:Nat):Int) jfr)) (q21 ((k-1:Nat):Int) jfs))
      (q21 2 (jMul jc (jMul jB jB S 0 RInt) S 0 RInt)),
    jSub (jAdd (jSub (jSub (q19 (2*S:Int) 4) jfp) jfr) jfs) (q21 2 (jMul jc (jMul jD jD S 0 RInt) S 0 RInt))
  ]
  have hvalid : ∀ j:Fin 4,q56 S 0 RInt (jets.getD j default) (fun δ u=>F δ u j):=by
    intro j
    fin_cases j
    · have hres:=q31 (q31 hv2 (q33 ((m-1:Nat):Int) hvfp))
        (q31 (q33 ((k-1:Nat):Int) hvfr) (q33 (((k-1)*(m-1):Nat):Int) hvfs))
      have hEq:(fun δ u=>2+(((m-1:Nat):Int):ℝ)*(3*fp_fn δ u-fp_fn δ u ^ 3) +
          ((((k-1:Nat):Int):ℝ)*(3*fr_fn δ u-fr_fn δ u ^ 3) +
            ((((k-1)*(m-1):Nat):Int):ℝ)*(3*fs_fn δ u-fs_fn δ u ^ 3))) =
          fun δ u=>F δ u 0:=by
        funext δ u;dsimp [F];push_cast;ring
      rw [← hEq];exact hres
    · have ht:=q33 (2:Int) (q36 hS hvc (q36 hS hvA hvA))
      have hres:=q32 (q32 (q32 (q31 hv2 (q33 ((m-1:Nat):Int) hvfp)) hvfr)
        (q33 ((m-1:Nat):Int) hvfs)) ht
      have hEq:(fun δ u=>2+(((m-1:Nat):Int):ℝ)*(3*fp_fn δ u-fp_fn δ u ^ 3) -
          (3*fr_fn δ u-fr_fn δ u ^ 3)-(((m-1:Nat):Int):ℝ)*(3*fs_fn δ u-fs_fn δ u ^ 3) -
          ((2:Int):ℝ)*(fc_fn δ u*((1+((m-1:ℕ):ℝ)*fp_fn δ u-fr_fn δ u-((m-1:ℕ):ℝ)*fs_fn δ u) *
            (1+((m-1:ℕ):ℝ)*fp_fn δ u-fr_fn δ u-((m-1:ℕ):ℝ)*fs_fn δ u)))) =
          fun δ u=>F δ u 1:=by
        funext δ u;dsimp [F];push_cast;ring
      rw [← hEq];exact hres
    · have ht:=q33 (2:Int) (q36 hS hvc (q36 hS hvB hvB))
      have hres:=q32 (q32 (q31 (q32 hv2 hvfp) (q33 ((k-1:Nat):Int) hvfr))
        (q33 ((k-1:Nat):Int) hvfs)) ht
      have hEq:(fun δ u=>2-(3*fp_fn δ u-fp_fn δ u ^ 3)+(((k-1:Nat):Int):ℝ)*(3*fr_fn δ u-fr_fn δ u ^ 3) -
          (((k-1:Nat):Int):ℝ)*(3*fs_fn δ u-fs_fn δ u ^ 3) -
          ((2:Int):ℝ)*(fc_fn δ u*((1-fp_fn δ u+((k-1:ℕ):ℝ)*fr_fn δ u-((k-1:ℕ):ℝ)*fs_fn δ u) *
            (1-fp_fn δ u+((k-1:ℕ):ℝ)*fr_fn δ u-((k-1:ℕ):ℝ)*fs_fn δ u)))) =
          fun δ u=>F δ u 2:=by
        funext δ u;dsimp [F];push_cast;ring
      rw [← hEq];exact hres
    · have ht:=q33 (2:Int) (q36 hS hvc (q36 hS hvD hvD))
      have hres:=q32 (q31 (q32 (q32 hv2 hvfp) hvfr) hvfs) ht
      have hEq:(fun δ u=>2-(3*fp_fn δ u-fp_fn δ u ^ 3)-(3*fr_fn δ u-fr_fn δ u ^ 3) +
          (3*fs_fn δ u-fs_fn δ u ^ 3) -
          ((2:Int):ℝ)*(fc_fn δ u*((1-fp_fn δ u-fr_fn δ u+fs_fn δ u)*(1-fp_fn δ u-fr_fn δ u+fs_fn δ u)))) =
          fun δ u=>F δ u 3:=by
        funext δ u;dsimp [F];push_cast;ring
      rw [← hEq];exact hres
  obtain ⟨u,hu,huF⟩:=q40 S Sc 0 RInt C jets F hban hvalid 0 (by simp)
  clear hvalid jets fj jfp jfr jfs hvfp hvfr hvfs hv1 hv2 hban
  have h0δ : |(0:ℝ)| ≤ ((0:Nat):ℝ)/(S:ℝ):=by simp
  have hp_b:=q47 hS hvp
    (by rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq];exact ⟨hp1,hp2⟩) h0δ hu
  have hr_b:=q47 hS hvr
    (by rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq];exact ⟨hr1,hr2⟩) h0δ hu
  have hs_b:=q47 hS hvs
    (by rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq];exact ⟨hs1,hs2⟩) h0δ hu
  have hc_pos:=q45 hS hvc (decide_eq_true_eq.mpr hc1) h0δ hu
  have hps_ne:fp_fn 0 u-fs_fn 0 u ≠ 0 :=
    q44 hS (q32 hvp hvs) (decide_eq_true_eq.mpr hps) h0δ hu
  have hrs_ne:fr_fn 0 u-fs_fn 0 u ≠ 0 :=
    q44 hS (q32 hvr hvs) (decide_eq_true_eq.mpr hrs) h0δ hu
  have hsig_ne:=q44 hS hvsig (decide_eq_true_eq.mpr hsig) h0δ hu
  have hA_ne:=q44 hS hvA (decide_eq_true_eq.mpr hA) h0δ hu
  have hB_ne:=q44 hS hvB (decide_eq_true_eq.mpr hB) h0δ hu
  have hD_ne:=q44 hS hvD (decide_eq_true_eq.mpr hD) h0δ hu
  exact q82 k m hk hm (fp_fn 0 u) (fr_fn 0 u) (fs_fn 0 u) (fc_fn 0 u)
    hp_b hr_b hs_b hc_pos (sub_ne_zero.mp hps_ne) (sub_ne_zero.mp hrs_ne)
    hsig_ne hA_ne hB_ne hD_ne
    (congr_fun huF ⟨0,by norm_num⟩) (congr_fun huF ⟨1,by norm_num⟩)
    (congr_fun huF ⟨2,by norm_num⟩) (congr_fun huF ⟨3,by norm_num⟩)
def q86 (S Sc ea eb em h RInt:Nat) (xm v:List Int) (C:List (List Int)):Bool :=
  let e:=q20 (em:Int) 4 S
  let js:=jVar 0 (xm.getD 0 0) (v.getD 0 0) 4 S
  let jq:=jVar 1 (xm.getD 1 0) (v.getD 1 0) 4 S
  let jr:=jVar 2 (xm.getD 2 0) (v.getD 2 0) 4 S
  let jb:=jVar 3 (xm.getD 3 0) (v.getD 3 0) 4 S
  let one:=q19 (S:Int) 4
  let two:=q19 (2*S:Int) 4
  let three:=q19 (3*S:Int) 4
  let jm:=fun x y:Jet=>jMul x y S h RInt
  let fj:=fun z:Jet=>jSub (q21 3 z) (jm (jm z z) z)
  let p:=jAdd js (jm e jq)
  let t:=jAdd two e
  let ome:=jSub one e
  let fp:=fj p;let fr:=fj jr;let fs:=fj js
  let b2:=jm jb jb
  let p2:=jm p p;let ps:=jm p js;let s2:=jm js js
  let r2:=jm jr jr;let rs:=jm jr js
  let D:=jAdd (jSub (jSub one p) jr) js
  let F0:=jAdd (jm e (jAdd two fr)) (jm ome (jAdd fp fs))
  let F1:=jSub (jm b2 (jSub three (jAdd p2 (jAdd ps s2))))
    (jm t (jAdd (q21 2 (jSub one jr)) (jm (jSub one (q21 2 e)) jq)))
  let F2:=jSub (jm b2 (jSub three (jAdd r2 (jAdd rs s2)))) (q21 2 (jm t (jSub one p)))
  let F3:=jSub (jm b2 (jAdd (jSub (jSub two fp) fr) fs)) (jm t (jm D D))
  let jets:=[F0,F1,F2,F3]
  let br0:=q14 ((v.getD 0 0).natAbs*h) S+RInt
  let br1:=q14 ((v.getD 1 0).natAbs*h) S+RInt
  let br2:=q14 ((v.getD 2 0).natAbs*h) S+RInt
  let br3:=q14 ((v.getD 3 0).natAbs*h) S+RInt
  let s_lo:=xm.getD 0 0-(br0:Int);let s_hi:=xm.getD 0 0+(br0:Int)
  let q_lo:=xm.getD 1 0-(br1:Int);let q_hi:=xm.getD 1 0+(br1:Int)
  let r_lo:=xm.getD 2 0-(br2:Int);let r_hi:=xm.getD 2 0+(br2:Int)
  let b_lo:=xm.getD 3 0-(br3:Int)
  let qmax:=max q_lo.natAbs q_hi.natAbs
  let pq_pad:=q14 (qmax*eb) S
  let p_lo:=s_lo-(if q_lo < 0 then (pq_pad:Int) else 0)
  let p_hi:=s_hi+(if 0 < q_hi then (pq_pad:Int) else 0)
  decide (0 < S) && decide (ea ≤ em) && decide (em ≤ eb) &&
  decide (em-ea ≤ h) && decide (eb-em ≤ h) &&
  q25 4 S Sc h RInt C jets &&
  decide ((S:Int) < p_lo) && decide (p_hi < 2*(S:Int)) &&
  decide ((S:Int) < r_lo) && decide (r_hi < 2*(S:Int)) &&
  decide ((S:Int) < s_lo) && decide (s_hi < 2*(S:Int)) &&
  decide (0 < b_lo) && decide (q_hi < 0) && decide (r_hi < s_lo) &&
  decide ((S:Int)+r_hi-2*s_lo+(q14 (q_lo.natAbs*eb) S:Int) < 0) &&
  decide ((S:Int)-r_lo+(q14 (q_lo.natAbs*eb) S:Int) < 0) &&
  decide ((S:Int)+q_hi-r_lo+(q14 (q_lo.natAbs*eb) S:Int) < 0)
lemma q87 {m S hInt RInt:Nat} (hS:0 < S) (idx:Fin m)
    (xm v:Int) {δ : ℝ} (hδ : |δ| ≤ (hInt:ℝ)/(S:ℝ))
    {u:Fin m→ℝ} (hu:u ∈ Metric.closedBall (0:Fin m→ℝ) ((RInt:ℝ)/(S:ℝ))) :
    let br:=q14 (v.natAbs*hInt) S+RInt
    ((xm-(br:Int):Int):ℝ)/(S:ℝ) ≤ ((xm:ℝ)+(v:ℝ)*δ)/(S:ℝ)+u idx ∧
    ((xm:ℝ)+(v:ℝ)*δ)/(S:ℝ)+u idx ≤ ((xm+(br:Int):Int):ℝ)/(S:ℝ):=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hv:=q34 hS (q28 (m:=m) (hInt:=hInt) (RInt:=RInt) hS idx xm v) hδ hu
  simp only [jVar] at hv
  have hdiv:q14 (S*RInt) S=RInt:=by
    simp only [q14]
    have h0:S*RInt+S-1=S*RInt+(S-1):=by omega
    rw [h0,Nat.mul_add_div hS,Nat.div_eq_of_lt (Nat.sub_lt hS Nat.one_pos),add_zero]
  rw [hdiv,add_zero] at hv
  push_cast at hv
  have hbound:=abs_le.mp hv
  constructor
  · push_cast
    linarith [hbound.1,
      show ((xm:ℝ)+(v:ℝ)*δ)/S+u idx-(xm:ℝ)/S=((v:ℝ)*δ / S+u idx) by ring,
      show ((xm:ℝ)-((q14 (v.natAbs*hInt) S:ℝ)+RInt))/S =
        (xm:ℝ)/S-((q14 (v.natAbs*hInt) S:ℝ)+RInt)/S by ring,
      show ((q14 (v.natAbs*hInt) S:ℝ)+RInt)/S =
        (q14 (v.natAbs*hInt) S:ℝ)/S+(RInt:ℝ)/S by ring]
  · push_cast
    linarith [hbound.2,
      show ((xm:ℝ)+(v:ℝ)*δ)/S+u idx-(xm:ℝ)/S=((v:ℝ)*δ / S+u idx) by ring,
      show ((xm:ℝ)+((q14 (v.natAbs*hInt) S:ℝ)+RInt))/S =
        (xm:ℝ)/S+((q14 (v.natAbs*hInt) S:ℝ)+RInt)/S by ring,
      show ((q14 (v.natAbs*hInt) S:ℝ)+RInt)/S =
        (q14 (v.natAbs*hInt) S:ℝ)/S+(RInt:ℝ)/S by ring]
lemma q88 (S Sc ea eb em h RInt:Nat) (xm v:List Int) (C:List (List Int))
    (hchk:q86 S Sc ea eb em h RInt xm v C=true)
    (m:ℕ) (hm:80 ≤ m) (hlo:(ea:ℝ)/(S:ℝ) ≤ 1/(m:ℝ)) (hhi:1/(m:ℝ) ≤ (eb:ℝ)/(S:ℝ)) :
    ∃ K:ShapeMatrix (2*m-1),
      HasRegularMorley K∧NoReflection K:=by
  dsimp [q86] at hchk
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hchk
  rcases hchk with ⟨hS,hea_em,hem_eb,h_ema,h_ebm,hban,
    hp_lo,hp_hi,hr_lo,hr_hi,hs_lo,hs_hi,hb_lo,hq_hi,hrs_lt,hB,hD,hA⟩
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hm0:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
  let δ : ℝ:=1/(m:ℝ)-(em:ℝ)/(S:ℝ)
  have hδ : |δ| ≤ (h:ℝ)/(S:ℝ):=by
    rw [abs_le]
    have h1:(ea:ℝ)/S ≤ (em:ℝ)/S:=div_le_div_of_nonneg_right (Nat.cast_le.mpr hea_em) hSR.le
    have h2:(em:ℝ)/S ≤ (eb:ℝ)/S:=div_le_div_of_nonneg_right (Nat.cast_le.mpr hem_eb) hSR.le
    have h3:((em:ℝ)-(ea:ℝ))/S ≤ (h:ℝ)/S:=by
      rw [← Nat.cast_sub hea_em]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h_ema) hSR.le
    have h4:((eb:ℝ)-(em:ℝ))/S ≤ (h:ℝ)/S:=by
      rw [← Nat.cast_sub hem_eb]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h_ebm) hSR.le
    have hs1:((em:ℝ)-(ea:ℝ))/S=(em:ℝ)/S-(ea:ℝ)/S:=by ring
    have hs2:((eb:ℝ)-(em:ℝ))/S=(eb:ℝ)/S-(em:ℝ)/S:=by ring
    constructor <;> dsimp [δ] <;> linarith [h1,h2,h3,h4,hlo,hhi,hs1,hs2]
  let je:=q20 (em:Int) 4 S
  let js:=jVar 0 (xm.getD 0 0) (v.getD 0 0) 4 S
  let jq:=jVar 1 (xm.getD 1 0) (v.getD 1 0) 4 S
  let jr:=jVar 2 (xm.getD 2 0) (v.getD 2 0) 4 S
  let jb:=jVar 3 (xm.getD 3 0) (v.getD 3 0) 4 S
  let fe_fn:ℝ→(Fin 4→ℝ)→ℝ:=fun d _=>(em:ℝ)/S+d
  let fs_fn:ℝ→(Fin 4→ℝ)→ℝ:=fun d u=>((xm.getD 0 0:ℝ)+(v.getD 0 0:ℝ)*d)/S+u 0
  let fq_fn:ℝ→(Fin 4→ℝ)→ℝ:=fun d u=>((xm.getD 1 0:ℝ)+(v.getD 1 0:ℝ)*d)/S+u 1
  let fr_fn:ℝ→(Fin 4→ℝ)→ℝ:=fun d u=>((xm.getD 2 0:ℝ)+(v.getD 2 0:ℝ)*d)/S+u 2
  let fb_fn:ℝ→(Fin 4→ℝ)→ℝ:=fun d u=>((xm.getD 3 0:ℝ)+(v.getD 3 0:ℝ)*d)/S+u 3
  have hve:q56 S h RInt je fe_fn:=by simpa [je,fe_fn] using q27 hS (em:Int)
  have hvs:q56 S h RInt js fs_fn:=by
    simpa [js,fs_fn,Fin.val_zero] using q28 (m:=4) (hInt:=h) (RInt:=RInt) hS ⟨0,by decide⟩ (xm.getD 0 0) (v.getD 0 0)
  have hvq:q56 S h RInt jq fq_fn:=by
    simpa [jq,fq_fn,Fin.val_one] using q28 (m:=4) (hInt:=h) (RInt:=RInt) hS ⟨1,by decide⟩ (xm.getD 1 0) (v.getD 1 0)
  have hvr:q56 S h RInt jr fr_fn:=by
    simpa [jr,fr_fn] using q28 (m:=4) (hInt:=h) (RInt:=RInt) hS ⟨2,by decide⟩ (xm.getD 2 0) (v.getD 2 0)
  have hvb:q56 S h RInt jb fb_fn:=by
    simpa [jb,fb_fn] using q28 (m:=4) (hInt:=h) (RInt:=RInt) hS ⟨3,by decide⟩ (xm.getD 3 0) (v.getD 3 0)
  have hv1:q56 (m:=4) S h RInt (q19 (S:Int) 4) (fun _ _=>(1:ℝ)):=by
    have hv:=q26 (m:=4) (S:=S) (hInt:=h) (RInt:=RInt) (S:Int)
    simpa [hSR.ne'] using hv
  have hv2:q56 (m:=4) S h RInt (q19 (2*(S:Int)) 4) (fun _ _=>(2:ℝ)):=by
    convert q26 (m:=4) (S:=S) (hInt:=h) (RInt:=RInt) (2*(S:Int))
    push_cast;field_simp [hSR.ne']
  have hv3:q56 (m:=4) S h RInt (q19 (3*(S:Int)) 4) (fun _ _=>(3:ℝ)):=by
    convert q26 (m:=4) (S:=S) (hInt:=h) (RInt:=RInt) (3*(S:Int))
    push_cast;field_simp [hSR.ne']
  let jm:=fun x y:Jet=>jMul x y S h RInt
  let fj:=fun z:Jet=>jSub (q21 3 z) (jm (jm z z) z)
  let jp:=jAdd js (jm je jq)
  let jt:=jAdd (q19 (2*S:Int) 4) je
  let jome:=jSub (q19 (S:Int) 4) je
  let jfp:=fj jp;let jfr:=fj jr;let jfs:=fj js
  let jb2:=jm jb jb
  let jp2:=jm jp jp;let jps:=jm jp js;let js2:=jm js js
  let jr2:=jm jr jr;let jrs:=jm jr js
  let jD:=jAdd (jSub (jSub (q19 (S:Int) 4) jp) jr) js
  let jF0:=jAdd (jm je (jAdd (q19 (2*S:Int) 4) jfr)) (jm jome (jAdd jfp jfs))
  let jF1:=jSub (jm jb2 (jSub (q19 (3*S:Int) 4) (jAdd jp2 (jAdd jps js2))))
    (jm jt (jAdd (q21 2 (jSub (q19 (S:Int) 4) jr)) (jm (jSub (q19 (S:Int) 4) (q21 2 je)) jq)))
  let jF2:=jSub (jm jb2 (jSub (q19 (3*S:Int) 4) (jAdd jr2 (jAdd jrs js2))))
    (q21 2 (jm jt (jSub (q19 (S:Int) 4) jp)))
  let jF3:=jSub (jm jb2 (jAdd (jSub (jSub (q19 (2*S:Int) 4) jfp) jfr) jfs)) (jm jt (jm jD jD))
  let fp_fn:=fun d u=>fs_fn d u+fe_fn d u*fq_fn d u
  let F:ℝ→(Fin 4→ℝ)→(Fin 4→ℝ):=fun d u i =>
    match i with
    | ⟨0,_⟩=>fe_fn d u*(2+(3*fr_fn d u-fr_fn d u ^ 3)) +
        (1-fe_fn d u)*((3*fp_fn d u-fp_fn d u ^ 3)+(3*fs_fn d u-fs_fn d u ^ 3))
    | ⟨1,_⟩=>fb_fn d u ^ 2*(3-fp_fn d u ^ 2-fp_fn d u*fs_fn d u-fs_fn d u ^ 2) -
        (2+fe_fn d u)*(2*(1-fr_fn d u)+(1-2*fe_fn d u)*fq_fn d u)
    | ⟨2,_⟩=>fb_fn d u ^ 2*(3-fr_fn d u ^ 2-fr_fn d u*fs_fn d u-fs_fn d u ^ 2) -
        2*(2+fe_fn d u)*(1-fp_fn d u)
    | ⟨3,_⟩=>fb_fn d u ^ 2*(2-(3*fp_fn d u-fp_fn d u ^ 3)-(3*fr_fn d u-fr_fn d u ^ 3)+(3*fs_fn d u-fs_fn d u ^ 3)) -
        (2+fe_fn d u)*(1-fp_fn d u-fr_fn d u+fs_fn d u) ^ 2
  have hvp:q56 S h RInt jp fp_fn:=q31 hvs (q36 hS hve hvq)
  have hvt:=q31 hv2 hve
  have hvome:=q32 hv1 hve
  have hvfp:=q48 hS jp hvp
  have hvfr:=q48 hS jr hvr
  have hvfs:=q48 hS js hvs
  have hvb2:=q36 hS hvb hvb
  have hvp2:=q36 hS hvp hvp
  have hvps:=q36 hS hvp hvs
  have hvs2:=q36 hS hvs hvs
  have hvr2:=q36 hS hvr hvr
  have hvrs:=q36 hS hvr hvs
  have hvD:=q31 (q32 (q32 hv1 hvp) hvr) hvs
  let jets:=[jF0,jF1,jF2,jF3]
  have hvalid : ∀ j:Fin 4,q56 S h RInt (jets.getD j default) (fun d u=>F d u j):=by
    intro j
    fin_cases j
    · exact q31 (q36 hS hve (q31 hv2 hvfr)) (q36 hS hvome (q31 hvfp hvfs))
    · have ht1:=q36 hS hvb2 (q32 hv3 (q31 hvp2 (q31 hvps hvs2)))
      have ht2:=q36 hS hvt (q31 (q33 2 (q32 hv1 hvr)) (q36 hS (q32 hv1 (q33 2 hve)) hvq))
      have hsub:=q32 ht1 ht2
      have hEq:(fun d u=>fb_fn d u*fb_fn d u*(3-(fp_fn d u*fp_fn d u+(fp_fn d u*fs_fn d u+fs_fn d u*fs_fn d u))) -
          (2+fe_fn d u)*(((2:Int):ℝ)*(1-fr_fn d u)+(1-((2:Int):ℝ)*fe_fn d u)*fq_fn d u)) =
          fun d u=>F d u 1:=by
        funext d u;push_cast;dsimp [F];ring
      rw [← hEq];exact hsub
    · have ht1:=q36 hS hvb2 (q32 hv3 (q31 hvr2 (q31 hvrs hvs2)))
      have ht2:=q33 2 (q36 hS hvt (q32 hv1 hvp))
      have hsub:=q32 ht1 ht2
      have hEq:(fun d u=>fb_fn d u*fb_fn d u*(3-(fr_fn d u*fr_fn d u+(fr_fn d u*fs_fn d u+fs_fn d u*fs_fn d u))) -
          ((2:Int):ℝ)*((2+fe_fn d u)*(1-fp_fn d u))) =
          fun d u=>F d u 2:=by
        funext d u;push_cast;dsimp [F];ring
      rw [← hEq];exact hsub
    · have ht1:=q36 hS hvb2 (q31 (q32 (q32 hv2 hvfp) hvfr) hvfs)
      have ht2:=q36 hS hvt (q36 hS hvD hvD)
      have hsub:=q32 ht1 ht2
      have hEq:(fun d u=>fb_fn d u*fb_fn d u*(2-(3*fp_fn d u-fp_fn d u ^ 3)-(3*fr_fn d u-fr_fn d u ^ 3) +
          (3*fs_fn d u-fs_fn d u ^ 3))-(2+fe_fn d u)*((1-fp_fn d u-fr_fn d u+fs_fn d u) *
          (1-fp_fn d u-fr_fn d u+fs_fn d u))) =
          fun d u=>F d u 3:=by
        funext d u;push_cast;dsimp [F];ring
      rw [← hEq];exact hsub
  obtain ⟨u,hu,huF⟩:=q40 S Sc h RInt C jets F hban hvalid δ hδ
  clear hvalid jets jF0 jF1 jF2 jF3 jD jr2 jrs jp2 jps js2 jb2 jfp jfr jfs jome jt jp
    hv1 hv2 hv3 hvp hvt hvome hvfp hvfr hvfs hvb2 hvp2 hvps hvs2 hvr2 hvrs hvD hve hvs hvq hvr hvb
    je js jq jr jb jm fj hban
  have he_eq:fe_fn δ u=1/(m:ℝ):=by dsimp [fe_fn,δ];ring
  have hbs:=q87 (m:=4) hS 0 (xm.getD 0 0) (v.getD 0 0) hδ hu
  have hbq:=q87 (m:=4) hS 1 (xm.getD 1 0) (v.getD 1 0) hδ hu
  have hbr:=q87 (m:=4) hS 2 (xm.getD 2 0) (v.getD 2 0) hδ hu
  have hbb:=q87 (m:=4) hS 3 (xm.getD 3 0) (v.getD 3 0) hδ hu
  dsimp only at hbs hbq hbr hbb
  push_cast at hbs hbq hbr hbb
  set s:=fs_fn δ u;set q:=fq_fn δ u;set r:=fr_fn δ u;set b:=fb_fn δ u
  have hq_neg:q < 0:=by
    have hlt:((xm.getD 1 0+(q14 ((v.getD 1 0).natAbs*h) S+RInt:Nat):Int):ℝ)/S < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hq_hi) hSR
    push_cast at hlt
    exact lt_of_le_of_lt hbq.2 hlt
  have hrs_lt' : r < s:=by
    have hlt:((xm.getD 2 0+(q14 ((v.getD 2 0).natAbs*h) S+RInt:Nat):Int):ℝ)/S <
        ((xm.getD 0 0-(q14 ((v.getD 0 0).natAbs*h) S+RInt:Nat):Int):ℝ)/S :=
      div_lt_div_of_pos_right (by exact_mod_cast hrs_lt) hSR
    push_cast at hlt
    linarith [hbr.2,hbs.1,hlt]
  have hb_pos:0 < b:=by
    have hlt:(0:ℝ) < ((xm.getD 3 0-(q14 ((v.getD 3 0).natAbs*h) S+RInt:Nat):Int):ℝ)/S :=
      div_pos (by exact_mod_cast hb_lo) hSR
    push_cast at hlt
    exact lt_of_lt_of_le hlt hbb.1
  have hr_bnd:1 < r∧r < 2:=by
    have h1:1 < ((xm.getD 2 0-(q14 ((v.getD 2 0).natAbs*h) S+RInt:Nat):Int):ℝ)/S:=by
      rw [one_lt_div hSR];exact_mod_cast hr_lo
    have h2:((xm.getD 2 0+(q14 ((v.getD 2 0).natAbs*h) S+RInt:Nat):Int):ℝ)/S < 2:=by
      rw [div_lt_iff₀ hSR];exact_mod_cast hr_hi
    push_cast at h1 h2
    exact ⟨lt_of_lt_of_le h1 hbr.1,lt_of_le_of_lt hbr.2 h2⟩
  have hs_bnd:1 < s∧s < 2:=by
    have h1:1 < ((xm.getD 0 0-(q14 ((v.getD 0 0).natAbs*h) S+RInt:Nat):Int):ℝ)/S:=by
      rw [one_lt_div hSR];exact_mod_cast hs_lo
    have h2:((xm.getD 0 0+(q14 ((v.getD 0 0).natAbs*h) S+RInt:Nat):Int):ℝ)/S < 2:=by
      rw [div_lt_iff₀ hSR];exact_mod_cast hs_hi
    push_cast at h1 h2
    exact ⟨lt_of_lt_of_le h1 hbs.1,lt_of_le_of_lt hbs.2 h2⟩
  let q_lo_i:=xm.getD 1 0-(q14 ((v.getD 1 0).natAbs*h) S+RInt:Nat)
  let q_hi_i:=xm.getD 1 0+(q14 ((v.getD 1 0).natAbs*h) S+RInt:Nat)
  have hqneg_bound : -(q) ≤ (q_lo_i.natAbs:ℝ)/S:=by
    have hl : -(q_lo_i:ℝ) ≤ (q_lo_i.natAbs:ℝ):=by
      rw [q0];exact neg_le_abs _
    have hl' : (-(q_lo_i:ℝ))/S ≤ (q_lo_i.natAbs:ℝ)/S:=div_le_div_of_nonneg_right hl hSR.le
    have hq_le:(q_lo_i:ℝ)/S ≤ q:=by
      dsimp only [q_lo_i];push_cast;exact hbq.1
    rw [neg_div] at hl'
    linarith [hl',hq_le]
  have hmq_bound:(1/(m:ℝ))*(-q) ≤ (q14 (q_lo_i.natAbs*eb) S:ℝ)/S:=by
    calc
      (1/(m:ℝ))*(-q) ≤ ((eb:ℝ)/S)*((q_lo_i.natAbs:ℝ)/S) :=
        mul_le_mul hhi hqneg_bound (neg_nonneg.mpr hq_neg.le) (div_nonneg (Nat.cast_nonneg _) hSR.le)
      _=((q_lo_i.natAbs*eb:ℕ):ℝ)/S/S:=by push_cast;ring
      _ ≤ (q14 (q_lo_i.natAbs*eb) S:ℝ)/S :=
        div_le_div_of_nonneg_right (q16 _ hS) hSR.le
  have hp_bnd:1 < s+q/m∧s+q/m < 2:=by
    have heq:(q/(m:ℝ)) = -((1/(m:ℝ))*(-q)):=by ring
    have hqmax_eb:(1/(m:ℝ))*(-q) ≤ (q14 (max q_lo_i.natAbs q_hi_i.natAbs*eb) S:ℝ)/S:=by
      have hle:q_lo_i.natAbs*eb ≤ max q_lo_i.natAbs q_hi_i.natAbs*eb :=
        Nat.mul_le_mul_right eb (le_max_left _ _)
      have hdiv_le:q14 (q_lo_i.natAbs*eb) S ≤ q14 (max q_lo_i.natAbs q_hi_i.natAbs*eb) S:=by
        have hadd:q_lo_i.natAbs*eb+S-1 ≤ max q_lo_i.natAbs q_hi_i.natAbs*eb+S-1:=by omega
        simp only [q14];exact Nat.div_le_div_right hadd
      exact hmq_bound.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdiv_le) hSR.le)
    have hqlneg:q_lo_i < 0:=by dsimp [q_lo_i,q_hi_i] at hq_hi ⊢;linarith
    constructor
    · have h1:(1:ℝ) < ((xm.getD 0 0-(q14 ((v.getD 0 0).natAbs*h) S+RInt:Nat):Int) -
          (if q_lo_i < 0 then (q14 (max q_lo_i.natAbs q_hi_i.natAbs*eb) S:Int) else 0):Int)/S :=
        (one_lt_div hSR).mpr (by exact_mod_cast hp_lo)
      rw [if_pos hqlneg] at h1
      push_cast at h1
      linarith [hbs.1,hqmax_eb,h1,heq,
        show ((xm.getD 0 0:ℝ)-((q14 ((v.getD 0 0).natAbs*h) S:ℝ)+RInt) -
          (q14 (max q_lo_i.natAbs q_hi_i.natAbs*eb) S:ℝ))/S =
          ((xm.getD 0 0:ℝ)-((q14 ((v.getD 0 0).natAbs*h) S:ℝ)+RInt))/S -
          (q14 (max q_lo_i.natAbs q_hi_i.natAbs*eb) S:ℝ)/S by ring]
    · have h2:(((xm.getD 0 0+(q14 ((v.getD 0 0).natAbs*h) S+RInt:Nat):Int) +
          (if 0 < q_hi_i then (q14 (max q_lo_i.natAbs q_hi_i.natAbs*eb) S:Int) else 0):Int):ℝ)/S < 2:=by
        rw [div_lt_iff₀ hSR];exact_mod_cast hp_hi
      have hqh_not : ¬ (0 < q_hi_i):=not_lt.mpr (le_of_lt hq_hi)
      rw [if_neg hqh_not,add_zero] at h2
      push_cast at h2
      have hqm_neg:q/(m:ℝ) < 0:=div_neg_of_neg_of_pos hq_neg hm0
      linarith [hbs.2,h2]
  have hD_neg:1-(s+q/m)-r+s < 0:=by
    have hlt:((S:Int)-(xm.getD 2 0-(q14 ((v.getD 2 0).natAbs*h) S+RInt:Nat)) +
        (q14 (q_lo_i.natAbs*eb) S:Int):ℝ)/S < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hD) hSR
    have hEqD:1-(s+q/m)-r+s=1-r+(1/(m:ℝ))*(-q):=by ring
    push_cast at hlt
    have h1m:1=(S:ℝ)/S:=(div_self hSR.ne').symm
    linarith [hbr.1,hmq_bound,hlt,hEqD,
      show ((S:ℝ)-((xm.getD 2 0:ℝ)-((q14 ((v.getD 2 0).natAbs*h) S:ℝ)+RInt)) +
        (q14 (q_lo_i.natAbs*eb) S:ℝ))/S =
        1-((xm.getD 2 0:ℝ)-((q14 ((v.getD 2 0).natAbs*h) S:ℝ)+RInt))/S +
        (q14 (q_lo_i.natAbs*eb) S:ℝ)/S by field_simp [hSR.ne']]
  have hB_neg:1-(s+q/m)+r-s < 0:=by
    have hlt:((S:Int)+(xm.getD 2 0+(q14 ((v.getD 2 0).natAbs*h) S+RInt:Nat)) -
        2*(xm.getD 0 0-(q14 ((v.getD 0 0).natAbs*h) S+RInt:Nat)) +
        (q14 (q_lo_i.natAbs*eb) S:Int):ℝ)/S < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hB) hSR
    have hEqB:1-(s+q/m)+r-s=1+r-2*s+(1/(m:ℝ))*(-q):=by ring
    push_cast at hlt
    linarith [hbr.2,hbs.1,hmq_bound,hlt,hEqB,
      show ((S:ℝ)+((xm.getD 2 0:ℝ)+((q14 ((v.getD 2 0).natAbs*h) S:ℝ)+RInt)) -
        2*((xm.getD 0 0:ℝ)-((q14 ((v.getD 0 0).natAbs*h) S:ℝ)+RInt)) +
        (q14 (q_lo_i.natAbs*eb) S:ℝ))/S =
        1+((xm.getD 2 0:ℝ)+((q14 ((v.getD 2 0).natAbs*h) S:ℝ)+RInt))/S -
        2*(((xm.getD 0 0:ℝ)-((q14 ((v.getD 0 0).natAbs*h) S:ℝ)+RInt))/S) +
        (q14 (q_lo_i.natAbs*eb) S:ℝ)/S by field_simp [hSR.ne']]
  have hA_neg:1+((m-1:ℕ):ℝ)*(s+q/m)-r-((m-1:ℕ):ℝ)*s < 0:=by
    have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ m),Nat.cast_one]
    have hEqA:1+((m-1:ℕ):ℝ)*(s+q/m)-r-((m-1:ℕ):ℝ)*s =
        1+q-r+(1/(m:ℝ))*(-q):=by
      rw [hm1];field_simp [hm0.ne'];ring
    have hlt:((S:Int)+q_hi_i-(xm.getD 2 0-(q14 ((v.getD 2 0).natAbs*h) S+RInt:Nat)) +
        (q14 (q_lo_i.natAbs*eb) S:Int):ℝ)/S < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hA) hSR
    dsimp only [q_hi_i] at hlt
    push_cast at hlt
    linarith [hbq.2,hbr.1,hmq_bound,hlt,hEqA,
      show ((S:ℝ)+((xm.getD 1 0:ℝ)+((q14 ((v.getD 1 0).natAbs*h) S:ℝ)+RInt)) -
        ((xm.getD 2 0:ℝ)-((q14 ((v.getD 2 0).natAbs*h) S:ℝ)+RInt)) +
        (q14 (q_lo_i.natAbs*eb) S:ℝ))/S =
        1+((xm.getD 1 0:ℝ)+((q14 ((v.getD 1 0).natAbs*h) S:ℝ)+RInt))/S -
        ((xm.getD 2 0:ℝ)-((q14 ((v.getD 2 0).natAbs*h) S:ℝ)+RInt))/S +
        (q14 (q_lo_i.natAbs*eb) S:ℝ)/S by field_simp [hSR.ne']]
  have hf0:=congr_fun huF ⟨0,by norm_num⟩
  have hf1:=congr_fun huF ⟨1,by norm_num⟩
  have hf2:=congr_fun huF ⟨2,by norm_num⟩
  have hf3:=congr_fun huF ⟨3,by norm_num⟩
  simp only [F,he_eq] at hf0 hf1 hf2 hf3
  have hpeq:fp_fn δ u=s+q/m:=by dsimp [fp_fn,s,q];rw [he_eq];ring
  rw [hpeq] at hf0 hf1 hf2 hf3
  exact q83 m (by omega) s q r b hp_bnd hr_bnd hs_bnd hb_pos hq_neg hrs_lt'
    hA_neg.ne hB_neg.ne hD_neg.ne hf0 hf1 hf2 hf3
structure TailIv where
  ea:Nat
  eb:Nat
  em:Nat
  h  : Nat
  R  : Nat
  xm:List Int
  v  : List Int
  C  : List (List Int)
def q89 (S mCut:Nat):List TailIv→Bool
  | []=>false
  | [iv]=>decide (S ≤ mCut*iv.eb)
  | a :: b :: rest=>decide (b.ea ≤ a.eb) && q89 S mCut (b :: rest)
def q90 (S mCut:Nat):List TailIv→Bool
  | []=>false
  | iv :: rest=>decide (iv.ea=0) && q89 S mCut (iv :: rest)
lemma q91 (S mCut:Nat) (hS:0 < S) (hmCut:0 < mCut) (ivs:List TailIv)
    (hlinks:q89 S mCut ivs=true) (m:ℕ) (hm:mCut ≤ m)
    (hhead : ∀ iv ∈ ivs.head?,(iv.ea:ℝ)/(S:ℝ) ≤ 1/(m:ℝ)) :
    ∃ iv ∈ ivs,(iv.ea:ℝ)/(S:ℝ) ≤ 1/(m:ℝ)∧1/(m:ℝ) ≤ (iv.eb:ℝ)/(S:ℝ):=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hm0:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
  induction ivs with
  | nil=>simp [q89] at hlinks
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨a,by simp,hhead a rfl,?_⟩
      simp only [q89,decide_eq_true_eq] at hlinks
      have h1:(S:ℝ) ≤ (m:ℝ)*(a.eb:ℝ):=by
        have hle:S ≤ m*a.eb:=hlinks.trans (Nat.mul_le_mul_right a.eb hm)
        exact_mod_cast hle
      rw [div_le_div_iff₀ hm0 hSR]
      linarith
    | cons b bs =>
      simp only [q89,Bool.and_eq_true,decide_eq_true_eq] at hlinks
      by_cases hle:1/(m:ℝ) ≤ (a.eb:ℝ)/(S:ℝ)
      · exact ⟨a,by simp,hhead a rfl,hle⟩
      · have hgt:(a.eb:ℝ)/(S:ℝ) < 1/(m:ℝ):=lt_of_not_ge hle
        have hb_ea:(b.ea:ℝ)/(S:ℝ) ≤ 1/(m:ℝ):=by
          have:(b.ea:ℝ)/(S:ℝ) ≤ (a.eb:ℝ)/(S:ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hlinks.1) hSR.le
          exact le_of_lt (lt_of_le_of_lt this hgt)
        obtain ⟨iv,hiv,hlo,hhi⟩:=ih hlinks.2 (fun iv' hiv'=>by simp at hiv';subst hiv';exact hb_ea)
        exact ⟨iv,by simp [hiv],hlo,hhi⟩
lemma q92 (S mCut:Nat) (hS:0 < S) (hmCut:0 < mCut) (ivs:List TailIv)
    (hcov:q90 S mCut ivs=true) (m:ℕ) (hm:mCut ≤ m) :
    ∃ iv ∈ ivs,(iv.ea:ℝ)/(S:ℝ) ≤ 1/(m:ℝ)∧1/(m:ℝ) ≤ (iv.eb:ℝ)/(S:ℝ):=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hm0:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
  cases ivs with
  | nil=>simp [q90] at hcov
  | cons a rest =>
    simp only [q90,Bool.and_eq_true,decide_eq_true_eq] at hcov
    refine q91 S mCut hS hmCut (a :: rest) hcov.2 m hm (fun iv hiv=>?_)
    simp at hiv;subst hiv
    rw [hcov.1]
    simp
lemma q93 (S Sc:Nat) (hS:0 < S) (ivs:List TailIv)
    (hcov:q90 S 80 ivs=true)
    (hall:ivs.all (fun iv=>q86 S Sc iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true)
    (m:ℕ) (hm:80 ≤ m) :
    ∃ K:ShapeMatrix (2*m-1),
      HasRegularMorley K∧NoReflection K:=by
  obtain ⟨iv,hiv,hlo,hhi⟩:=q92 S 80 hS (by norm_num) ivs hcov m hm
  rw [List.all_eq_true] at hall
  exact q88 S Sc iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C (hall iv hiv) m hm hlo hhi
end FamilyRook
section FamilyApex
def q94 (k m:ℕ) (p r s w:ℝ):Matrix ((Fin k × Fin m) ⊕ Unit) ((Fin k × Fin m) ⊕ Unit) ℝ :=
  fun a b =>
    match a,b with
    | Sum.inl x,Sum.inl y=>q59 k m p r s x y
    | Sum.inl _,Sum.inr _=>w
    | Sum.inr _,Sum.inl _=>w
    | Sum.inr _,Sum.inr _=>1
lemma q95 (k m:ℕ) (p r s w:ℝ) (a b:(Fin k × Fin m) ⊕ Unit) :
    q94 k m p r s w a b=q94 k m p r s w b a:=by
  cases a with
  | inl x=>cases b with
    | inl y=>exact q60 k m p r s x y
    | inr _=>rfl
  | inr _=>cases b with
    | inl _=>rfl
    | inr _=>rfl
lemma q96 (k m:ℕ) (p r s w:ℝ) (a:(Fin k × Fin m) ⊕ Unit) :
    q94 k m p r s w a a=1:=by
  cases a with
  | inl x=>exact q61 k m p r s x
  | inr _=>rfl
lemma q97 (k m:ℕ) (p r s w:ℝ)
    (hp:1 < p∧p < 2) (hr:1 < r∧r < 2) (hs:1 < s∧s < 2) (hw:1 < w∧w < 2)
    (a b:(Fin k × Fin m) ⊕ Unit) (hab:a ≠ b) :
    1 < q94 k m p r s w a b∧q94 k m p r s w a b < 2:=by
  cases a with
  | inl x=>cases b with
    | inl y=>exact q62 k m p r s hp hr hs x y (fun h=>hab (by simp [h]))
    | inr _=>exact hw
  | inr _=>cases b with
    | inl _=>exact hw
    | inr u=>cases u;exact absurd rfl hab
lemma q98 (k m:ℕ) (hk:2 ≤ k) (hm:3 ≤ m)
    (p r s w:ℝ) (hps:p ≠ s) (hrs:r ≠ s) (hws:w ≠ s) :
    ∀ a b:(Fin k × Fin m) ⊕ Unit,a ≠ b →
      ∃ c:(Fin k × Fin m) ⊕ Unit,c ≠ a∧c ≠ b ∧
        q94 k m p r s w a c ≠ q94 k m p r s w b c:=by
  have ex_i : ∀ i:Fin k,∃ i' : Fin k,i' ≠ i:=fun i =>
    if h0:i=⟨0,by omega⟩ then ⟨⟨1,by omega⟩,by simp [h0,Fin.ext_iff]⟩
    else ⟨⟨0,by omega⟩,Ne.symm h0⟩
  have ex_j : ∀ j:Fin m,∃ j' : Fin m,j' ≠ j:=fun j =>
    if h0:j=⟨0,by omega⟩ then ⟨⟨1,by omega⟩,by simp [h0,Fin.ext_iff]⟩
    else ⟨⟨0,by omega⟩,Ne.symm h0⟩
  intro a b hab
  cases a with
  | inl x=>cases b with
    | inl y =>
      obtain ⟨c,hca,hcb,hne⟩:=q63 k m hk hm p r s hps hrs x y (fun h=>hab (by simp [h]))
      exact ⟨Sum.inl c,by simp [hca],by simp [hcb],hne⟩
    | inr _ =>
      obtain ⟨i',hi'⟩:=ex_i x.1
      obtain ⟨j',hj'⟩:=ex_j x.2
      have hnex:x ≠ (i',j'):=fun h=>hi' (congrArg Prod.fst h).symm
      refine ⟨Sum.inl (i',j'),by simp [hnex.symm],by simp,?_⟩
      simp only [q94,q59,if_neg hnex,if_neg hi'.symm,if_neg hj'.symm]
      exact hws.symm
  | inr _=>cases b with
    | inl y =>
      obtain ⟨i',hi'⟩:=ex_i y.1
      obtain ⟨j',hj'⟩:=ex_j y.2
      have hney:y ≠ (i',j'):=fun h=>hi' (congrArg Prod.fst h).symm
      refine ⟨Sum.inl (i',j'),by simp,by simp [hney.symm],?_⟩
      simp only [q94,q59,if_neg hney,if_neg hi'.symm,if_neg hj'.symm]
      exact hws
    | inr u=>cases u;exact absurd rfl hab
lemma q99 (k m:ℕ) (hk:1 ≤ k) (hm:1 ≤ m) (p r s w:ℝ)
    (hsig:1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s ≠ 0)
    (hdet:1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s -
      ((k*m:ℕ):ℝ)*w ^ 2 ≠ 0)
    (hA:1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s ≠ 0)
    (hB:1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s ≠ 0)
    (hD:1-p-r+s ≠ 0)
    (v:(Fin k × Fin m) ⊕ Unit→ℝ) (hv:(q94 k m p r s w).mulVec v=0):v=0:=by
  let u:Fin k × Fin m→ℝ:=fun x=>v (Sum.inl x)
  let xa:ℝ:=v (Sum.inr ())
  have ha_eq:w*(∑ x:Fin k × Fin m,u x)+xa=0:=by
    have h0:=congr_fun hv (Sum.inr ())
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_unique,PUnit.default_eq_unit,
      q94,Pi.zero_apply,one_mul,← Finset.mul_sum] at h0
    exact h0
  have hx_eq : ∀ x:Fin k × Fin m,((q59 k m p r s).mulVec u) x+w*xa=0:=by
    intro x
    have hx:=congr_fun hv (Sum.inl x)
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_unique,
      q94,Pi.zero_apply] at hx
    exact hx
  let T:ℝ:=∑ x:Fin k × Fin m,u x
  have hrowSum : ∀ y:Fin k × Fin m,∑ x:Fin k × Fin m,q59 k m p r s x y =
      1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s:=by
    intro y
    have hs:(∑ x:Fin k × Fin m,q59 k m p r s x y)=∑ x:Fin k × Fin m,q59 k m p r s y x :=
      Finset.sum_congr rfl fun x _=>q60 k m p r s x y
    rw [hs]
    exact q81 k m hk hm p r s y
  have hsum_u:(1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s)*T +
      ((k*m:ℕ):ℝ)*w*xa=0:=by
    have hsum:=Finset.sum_eq_zero fun x (_:x ∈ Finset.univ)=>hx_eq x
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,nsmul_eq_mul] at hsum
    have h1 : ∑ x:Fin k × Fin m,((q59 k m p r s).mulVec u) x =
        (1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s)*T:=by
      simp only [Matrix.mulVec,dotProduct]
      rw [Finset.sum_comm]
      calc
        ∑ y:Fin k × Fin m,∑ x:Fin k × Fin m,q59 k m p r s x y*u y
          = ∑ y:Fin k × Fin m,(∑ x:Fin k × Fin m,q59 k m p r s x y)*u y:=by
              refine Finset.sum_congr rfl fun y _=>by rw [Finset.sum_mul]
        _=∑ y:Fin k × Fin m,
              (1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s)*u y:=by
              refine Finset.sum_congr rfl fun y _=>by rw [hrowSum y]
        _=_:=by rw [← Finset.mul_sum]
    rw [h1] at hsum
    linarith [hsum]
  have hT0:T=0:=by
    have hxa:xa = -w*T:=by dsimp [T];linarith
    rw [hxa] at hsum_u
    have hfac:(1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s -
        ((k*m:ℕ):ℝ)*w ^ 2)*T=0:=by linarith
    exact (mul_eq_zero.mp hfac).resolve_left hdet
  have hxa0:xa=0:=by
    dsimp [T] at hT0
    rw [hT0,mul_zero,zero_add] at ha_eq
    exact ha_eq
  have hu0:u=0:=by
    have hmul:(q59 k m p r s).mulVec u=0:=by
      ext x
      have hx:=hx_eq x
      rw [hxa0,mul_zero,add_zero] at hx
      exact hx
    exact q80 k m hk hm p r s hsig hA hB hD u hmul
  ext a
  cases a with
  | inl x=>exact congr_fun hu0 x
  | inr u'=>cases u';exact hxa0
lemma q100 (k m:ℕ) (hk:2 ≤ k) (hm:3 ≤ m)
    (p r s w b dr:ℝ) (hb_pos:0 < b)
    (hN0R:(0:ℝ) < ((k*m:ℕ):ℝ)) (hNR:(0:ℝ) < ((k*m+1:ℕ):ℝ))
    (hdr2:4*dr ^ 2=((k*m+1:ℕ):ℝ)/(((k*m:ℕ):ℝ)*b ^ 2))
    (heq0:4+2*((m-1:ℕ):ℝ)*(3*p-p ^ 3)+2*((k-1:ℕ):ℝ)*(3*r-r ^ 3) +
      2*(((k-1)*(m-1):ℕ):ℝ)*(3*s-s ^ 3)-((k*m:ℕ):ℝ)*(3*w-w ^ 3) ^ 2=0)
    (heqA:((k*m:ℕ):ℝ)*b ^ 2*(2+((m-1:ℕ):ℝ)*(3*p-p ^ 3)-(3*r-r ^ 3) -
      ((m-1:ℕ):ℝ)*(3*s-s ^ 3)) -
      2*((k*m+1:ℕ):ℝ)*(1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s) ^ 2=0)
    (heqB:((k*m:ℕ):ℝ)*b ^ 2*(2-(3*p-p ^ 3)+((k-1:ℕ):ℝ)*(3*r-r ^ 3) -
      ((k-1:ℕ):ℝ)*(3*s-s ^ 3)) -
      2*((k*m+1:ℕ):ℝ)*(1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s) ^ 2=0)
    (heqD:((k*m:ℕ):ℝ)*b ^ 2*(2-(3*p-p ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3)) -
      2*((k*m+1:ℕ):ℝ)*(1-p-r+s) ^ 2=0)
    (hσ_w_eq:2*((1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s) -
      ((k*m:ℕ):ℝ)*w*(w-b))=((k*m:ℕ):ℝ)*b*(3*w-w ^ 3))
    (x y:Fin k × Fin m) :
    (3*q59 k m p r s x y-q59 k m p r s x y ^ 3)/2 =
      4*(dr ^ 2*(q59 k m p r s*q59 k m p r s) x y+((w-b)*dr) ^ 2*w*w -
        dr*((1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s) +
          w*(w-b)) *
        (dr*((1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s) +
          w*(w-b)))/((k*m+1:ℕ):ℝ)):=by
  let N0:ℕ:=k*m
  let N:ℕ:=N0+1
  let σ : ℝ:=1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s
  have hsq:=q79 k m (by omega) (by omega) p r s x y
  have hN_eq:(N:ℝ)=(N0:ℝ)+1:=by simp [N]
  have hnG:(3*q59 k m p r s x y-q59 k m p r s x y ^ 3)/2 =
      q59 k m ((3*p-p ^ 3)/2) ((3*r-r ^ 3)/2) ((3*s-s ^ 3)/2) x y:=by
    simp only [q59];split_ifs <;> ring
  rw [hnG,q68 k m (by omega) (by omega)]
  have hE0_val:(1+((m-1:ℕ):ℝ)*((3*p-p ^ 3)/2) +
      ((k-1:ℕ):ℝ)*((3*r-r ^ 3)/2) +
      (((k-1)*(m-1):ℕ):ℝ)*((3*s-s ^ 3)/2))*(1/((k:ℝ)*(m:ℝ))) =
      (3*w-w ^ 3) ^ 2/4:=by
    have hkm_ne:(k:ℝ)*(m:ℝ) ≠ 0:=by positivity
    rw [mul_one_div,div_eq_iff hkm_ne]
    have he0':=heq0;push_cast at he0' ⊢
    linear_combination he0' / 4
  have h4dr : ∀ X Y:ℝ,((k*m:ℕ):ℝ)*b ^ 2*(2*X)-2*((k*m+1:ℕ):ℝ)*Y=0 →
      X=4*dr ^ 2*Y:=by
    intro X Y hxy
    rw [hdr2,div_mul_eq_mul_div]
    have hne1:((k*m:ℕ):ℝ) ≠ 0:=hN0R.ne'
    have hne2:b ^ 2 ≠ 0:=pow_ne_zero 2 hb_pos.ne'
    rw [eq_div_iff (mul_ne_zero hne1 hne2)]
    linear_combination hxy/2
  have hEA_val:1+((m-1:ℕ):ℝ)*((3*p-p ^ 3)/2)-(3*r-r ^ 3)/2 -
      ((m-1:ℕ):ℝ)*((3*s-s ^ 3)/2) =
      4*dr ^ 2*(1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s) ^ 2:=by
    apply h4dr
    rw [show 2*(1+((m-1:ℕ):ℝ)*((3*p-p ^ 3)/2)-(3*r-r ^ 3)/2 -
      ((m-1:ℕ):ℝ)*((3*s-s ^ 3)/2)) =
      2+((m-1:ℕ):ℝ)*(3*p-p ^ 3)-(3*r-r ^ 3)-((m-1:ℕ):ℝ)*(3*s-s ^ 3) by ring]
    exact heqA
  have hEB_val:1-(3*p-p ^ 3)/2+((k-1:ℕ):ℝ)*((3*r-r ^ 3)/2) -
      ((k-1:ℕ):ℝ)*((3*s-s ^ 3)/2) =
      4*dr ^ 2*(1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s) ^ 2:=by
    apply h4dr
    rw [show 2*(1-(3*p-p ^ 3)/2+((k-1:ℕ):ℝ)*((3*r-r ^ 3)/2) -
      ((k-1:ℕ):ℝ)*((3*s-s ^ 3)/2)) =
      2-(3*p-p ^ 3)+((k-1:ℕ):ℝ)*(3*r-r ^ 3)-((k-1:ℕ):ℝ)*(3*s-s ^ 3) by ring]
    exact heqB
  have hED_val:1-(3*p-p ^ 3)/2-(3*r-r ^ 3)/2+(3*s-s ^ 3)/2 =
      4*dr ^ 2*(1-p-r+s) ^ 2:=by
    apply h4dr
    rw [show 2*(1-(3*p-p ^ 3)/2-(3*r-r ^ 3)/2+(3*s-s ^ 3)/2) =
      2-(3*p-p ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3) by ring]
    exact heqD
  have hleft:4*(dr ^ 2*(q59 k m p r s*q59 k m p r s) x y+((w-b)*dr) ^ 2*w*w -
      dr*(σ+w*(w-b))*(dr*(σ+w*(w-b)))/((k*m+1:ℕ):ℝ)) =
      4*dr ^ 2*((q59 k m p r s*q59 k m p r s) x y - σ ^ 2/((k:ℝ)*(m:ℝ))) +
      4*dr ^ 2*(σ ^ 2/(N0:ℝ)+(w-b) ^ 2*w ^ 2-(σ+w*(w-b)) ^ 2/(N:ℝ)):=by
    dsimp [N,N0];push_cast;ring
  have hconst_eq:4*dr ^ 2*(σ ^ 2/(N0:ℝ)+(w-b) ^ 2*w ^ 2-(σ+w*(w-b)) ^ 2/(N:ℝ)) =
      (3*w-w ^ 3) ^ 2/4:=by
    have hid : σ ^ 2/(N0:ℝ)+(w-b) ^ 2*w ^ 2-(σ+w*(w-b)) ^ 2/(N:ℝ) =
        (σ - (N0:ℝ)*w*(w-b)) ^ 2/((N0:ℝ)*(N:ℝ)):=by
      have hN0n:(N0:ℝ) ≠ 0:=hN0R.ne'
      have hNn:(N:ℝ) ≠ 0:=hNR.ne'
      rw [hN_eq];field_simp [hN0n,hNn];ring
    rw [hid,show 4*dr ^ 2*((σ - (N0:ℝ)*w*(w-b)) ^ 2/((N0:ℝ)*(N:ℝ))) =
      (4*dr ^ 2)/((N0:ℝ)*(N:ℝ))*(σ - (N0:ℝ)*w*(w-b)) ^ 2 by ring,hdr2]
    have hdiv:(σ - (N0:ℝ)*w*(w-b))=(N0:ℝ)*b*(3*w-w ^ 3)/2:=by linarith only [hσ_w_eq]
    rw [hdiv]
    have hN0n:(N0:ℝ) ≠ 0:=hN0R.ne'
    have hNn:(N:ℝ) ≠ 0:=hNR.ne'
    field_simp [hN0n,hNn,hb_pos.ne']
    dsimp only [N,N0];ring
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,q64] at hsq ⊢
  rw [hE0_val,hEA_val,hEB_val,hED_val,hleft,hconst_eq,hsq]
  ring
lemma q101 (k m:ℕ) (hk:2 ≤ k) (hm:3 ≤ m) (p r s w b:ℝ)
    (hp:1 < p∧p < 2) (hr:1 < r∧r < 2) (hs:1 < s∧s < 2) (hw:1 < w∧w < 2)
    (hw3:3 < w ^ 2) (hb_pos:0 < b) (hbw:b < w)
    (hps:p ≠ s) (hrs:r ≠ s) (hws:w ≠ s)
    (hdet:1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s -
      ((k*m:ℕ):ℝ)*w ^ 2 ≠ 0)
    (hA:1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s ≠ 0)
    (hB:1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s ≠ 0)
    (hD:1-p-r+s ≠ 0)
    (heq0:4+2*((m-1:ℕ):ℝ)*(3*p-p ^ 3)+2*((k-1:ℕ):ℝ)*(3*r-r ^ 3) +
      2*(((k-1)*(m-1):ℕ):ℝ)*(3*s-s ^ 3)-((k*m:ℕ):ℝ)*(3*w-w ^ 3) ^ 2=0)
    (heqA:((k*m:ℕ):ℝ)*b ^ 2*(2+((m-1:ℕ):ℝ)*(3*p-p ^ 3)-(3*r-r ^ 3) -
      ((m-1:ℕ):ℝ)*(3*s-s ^ 3)) -
      2*((k*m+1:ℕ):ℝ)*(1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s) ^ 2=0)
    (heqB:((k*m:ℕ):ℝ)*b ^ 2*(2-(3*p-p ^ 3)+((k-1:ℕ):ℝ)*(3*r-r ^ 3) -
      ((k-1:ℕ):ℝ)*(3*s-s ^ 3)) -
      2*((k*m+1:ℕ):ℝ)*(1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s) ^ 2=0)
    (heqD:((k*m:ℕ):ℝ)*b ^ 2*(2-(3*p-p ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3)) -
      2*((k*m+1:ℕ):ℝ)*(1-p-r+s) ^ 2=0)
    (heq4:2*(1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s) -
      2*((k*m:ℕ):ℝ)*w*(w-b)-((k*m:ℕ):ℝ)*b*(3*w-w ^ 3)=0) :
    ∃ K:ShapeMatrix (k*m),
      HasRegularMorley K∧NoReflection K:=by
  let N0:ℕ:=k*m
  let N:ℕ:=N0+1
  have hN0_pos:0 < N0:=Nat.mul_pos (by omega) (by omega)
  have hN0R:(0:ℝ) < (N0:ℝ):=Nat.cast_pos.mpr hN0_pos
  have hNR:(0:ℝ) < (N:ℝ):=Nat.cast_pos.mpr (Nat.succ_pos N0)
  have hp0:0 < p:=by linarith [hp.1]
  have hr0:0 < r:=by linarith only [hr.1]
  have hs0:0 < s:=by linarith only [hs.1]
  have hw0:0 < w:=by linarith only [hw.1]
  let σ : ℝ:=1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s
  have hsig_pos:0 < σ:=by positivity
  let e:Fin (N0+1) ≃ (Fin k × Fin m) ⊕ Unit :=
    (finSumFinEquiv (m:=N0) (n:=1)).symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.equivPUnit (Fin 1)))
  let K:=q94 k m p r s w
  let dr:ℝ:=Real.sqrt ((N:ℝ)/(N0:ℝ))/(2*b)
  let da:ℝ:=(w-b)*dr
  let d:(Fin k × Fin m) ⊕ Unit→ℝ:=fun a=>match a with | Sum.inl _=>dr | Sum.inr _=>da
  let Svec:(Fin k × Fin m) ⊕ Unit→ℝ:=fun a =>
    match a with | Sum.inl _=>1 | Sum.inr _=>-(N0:ℝ)*(3*w-w ^ 3)/2
  have hdr_pos:0 < dr:=div_pos (Real.sqrt_pos.mpr (div_pos hNR hN0R)) (by linarith only [hb_pos])
  have hda_pos:0 < da:=mul_pos (by linarith only [hbw]) hdr_pos
  have hdr2:4*dr ^ 2=(N:ℝ)/((N0:ℝ)*b ^ 2):=by
    dsimp [dr]
    rw [div_pow,Real.sq_sqrt (div_nonneg hNR.le hN0R.le)]
    field_simp [hN0R.ne',hb_pos.ne']
    ring
  have hfw_neg:3*w-w ^ 3 < 0:=by nlinarith only [hw.1,hw3]
  have hS_pos : ∀ a,0 < Svec a:=by
    intro a;cases a with
    | inl _=>norm_num
    | inr _ =>
      dsimp [Svec]
      have hneg:0 < -(3*w-w ^ 3):=neg_pos.mpr hfw_neg
      exact div_pos (by rw [neg_mul,← mul_neg];exact mul_pos hN0R hneg) zero_lt_two
  refine ⟨fun i j=>K (e i) (e j),?_,?_⟩
  · refine q41 e K d Svec
      (q95 k m p r s w) (q96 k m p r s w)
      (q97 k m p r s w hp hr hs hw)
      (fun a=>by cases a <;> assumption) hS_pos
      (q99 k m (by omega) (by omega) p r s w hsig_pos.ne' hdet hA hB hD)
      ?_ ?_
    · have hcard:((Fintype.card ((Fin k × Fin m) ⊕ Unit):ℕ):ℝ)=(N:ℝ):=by
        simp [N,N0,Fintype.card_sum,Fintype.card_prod]
      have hdot_inl : ∀ x:Fin k × Fin m,
          ∑ p' : (Fin k × Fin m) ⊕ Unit,d p'*K (Sum.inl x) p'=dr*(σ+w*(w-b)):=by
        intro x
        rw [Fintype.sum_sum_type];simp only [Fintype.sum_unique,PUnit.default_eq_unit]
        have hs1 : ∑ y:Fin k × Fin m,d (Sum.inl y)*K (Sum.inl x) (Sum.inl y)=dr*σ:=by
          simp only [d,K,q94,← Finset.mul_sum]
          rw [q81 k m (by omega) (by omega)]
        rw [hs1]
        simp only [d,K,q94,da]
        ring
      have hdot_inr : ∑ p' : (Fin k × Fin m) ⊕ Unit,d p'*K (Sum.inr ()) p'=dr*((N:ℝ)*w-b):=by
        rw [Fintype.sum_sum_type];simp only [Fintype.sum_unique,PUnit.default_eq_unit]
        simp only [d,K,q94,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
          Fintype.card_fin,nsmul_eq_mul,mul_one,da]
        have hN_eq:(N:ℝ)=(k*m:ℕ)+1:=by simp [N,N0]
        rw [hN_eq];push_cast;ring
      have hdot_col : ∀ y,∑ p' : (Fin k × Fin m) ⊕ Unit,d p'*K p' y =
          ∑ p' : (Fin k × Fin m) ⊕ Unit,d p'*K y p':=by
        intro y;refine Finset.sum_congr rfl fun p' _=>?_;dsimp [K];rw [q95]
      have hσ_w_eq:2*(σ - (N0:ℝ)*w*(w-b))=(N0:ℝ)*b*(3*w-w ^ 3):=by
        dsimp [σ,N0];linarith only [heq4]
      intro a b'
      rw [hcard,hdot_col b']
      cases a with
      | inr u1 =>
        cases u1
        cases b' with
        | inr u2 =>
          cases u2
          rw [hdot_inr,Fintype.sum_sum_type]
          simp only [Fintype.sum_unique,PUnit.default_eq_unit,Fintype.card_unique,Nat.cast_one,
            one_mul,K,q94,d,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
            Fintype.card_fin,nsmul_eq_mul,mul_one]
          have hN_eq:(N:ℝ)=(N0:ℝ)+1:=by simp [N]
          simp only [da]
          have hN0n:(N0:ℝ) ≠ 0:=hN0R.ne'
          have hNn:(N:ℝ) ≠ 0:=hNR.ne'
          have hbn:b ≠ 0:=hb_pos.ne'
          have hcalc:4*(((k*m:ℕ):ℝ)*(dr ^ 2*w*w)+((w-b)*dr) ^ 2 -
              dr*((N:ℝ)*w-b)*(dr*((N:ℝ)*w-b))/(N:ℝ)) =
              (4*dr ^ 2)*(((N0:ℝ)*w ^ 2+(w-b) ^ 2)-((N:ℝ)*w-b) ^ 2/(N:ℝ)):=by
            dsimp [N0];ring
          rw [hcalc,hdr2,hN_eq]
          field_simp [hN0n,hbn]
          ring
        | inl y =>
          rw [hdot_inr,hdot_inl y,Fintype.sum_sum_type];simp only [Fintype.sum_unique,PUnit.default_eq_unit]
          have hs_y : ∑ x:Fin k × Fin m,d (Sum.inl x) ^ 2*K (Sum.inr ()) (Sum.inl x)*K (Sum.inl x) (Sum.inl y) =
              dr ^ 2*w*σ:=by
            have hcoly : ∑ x:Fin k × Fin m,q59 k m p r s x y=σ:=by
              have hs:(∑ x:Fin k × Fin m,q59 k m p r s x y) =
                  ∑ x:Fin k × Fin m,q59 k m p r s y x :=
                Finset.sum_congr rfl fun x _=>q60 k m p r s x y
              rw [hs];exact q81 k m (by omega) (by omega) p r s y
            simp only [d,K,q94,← Finset.mul_sum,hcoly]
          rw [hs_y]
          simp only [d,K,q94,PUnit.default_eq_unit,one_mul,mul_one,da]
          have hN_eq:(N:ℝ)=(N0:ℝ)+1:=by simp [N]
          have hcalc:4*(dr ^ 2*w*σ+((w-b)*dr) ^ 2*w -
              dr*((N:ℝ)*w-b)*(dr*(σ+w*(w-b)))/(N:ℝ)) =
              (4*dr ^ 2)*(b/(N:ℝ))*(σ - (N0:ℝ)*w*(w-b)):=by
            rw [hN_eq];field_simp [hNR.ne'];ring
          rw [hcalc,hdr2]
          have hb_ne:b ≠ 0:=hb_pos.ne'
          field_simp [hN0R.ne',hNR.ne',hb_ne]
          have hσw':=hσ_w_eq;dsimp [σ] at hσw' ⊢
          linarith only [hσw']
      | inl x=>cases b' with
        | inr u2 =>
          cases u2
          rw [hdot_inl x,hdot_inr,Fintype.sum_sum_type];simp only [Fintype.sum_unique,PUnit.default_eq_unit]
          have hs_x : ∑ z:Fin k × Fin m,d (Sum.inl z) ^ 2*K (Sum.inl x) (Sum.inl z)*K (Sum.inl z) (Sum.inr ()) =
              dr ^ 2*σ*w:=by
            simp only [d,K,q94,← Finset.mul_sum,← Finset.sum_mul,
              q81 k m (by omega) (by omega)]
            ring
          rw [hs_x]
          simp only [d,K,q94,PUnit.default_eq_unit,mul_one,da]
          have hN_eq:(N:ℝ)=(N0:ℝ)+1:=by simp [N]
          have hcalc:4*(dr ^ 2*σ*w+((w-b)*dr) ^ 2*w -
              dr*(σ+w*(w-b))*(dr*((N:ℝ)*w-b))/(N:ℝ)) =
              (4*dr ^ 2)*(b/(N:ℝ))*(σ - (N0:ℝ)*w*(w-b)):=by
            rw [hN_eq];field_simp [hNR.ne'];ring
          rw [hcalc,hdr2]
          have hb_ne:b ≠ 0:=hb_pos.ne'
          field_simp [hN0R.ne',hNR.ne',hb_ne]
          have hσw':=hσ_w_eq;dsimp [σ] at hσw' ⊢
          linarith only [hσw']
        | inl y =>
          rw [hdot_inl x,hdot_inl y,Fintype.sum_sum_type];simp only [Fintype.sum_unique,PUnit.default_eq_unit]
          have hKK : ∑ z:Fin k × Fin m,d (Sum.inl z) ^ 2*K (Sum.inl x) (Sum.inl z)*K (Sum.inl z) (Sum.inl y) =
              dr ^ 2*(q59 k m p r s*q59 k m p r s) x y:=by
            simp only [d,K,q94,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
          rw [hKK]
          simp only [d,K,q94,PUnit.default_eq_unit,da]
          exact q100 k m hk hm p r s w b dr hb_pos hN0R hNR hdr2 heq0 heqA heqB heqD hσ_w_eq x y
    · intro a
      rw [Fintype.sum_sum_type];simp only [Fintype.sum_unique,PUnit.default_eq_unit]
      cases a with
      | inr u1 =>
        cases u1
        simp only [K,q94,Svec,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
          Fintype.card_fin,nsmul_eq_mul,mul_one,PUnit.default_eq_unit]
        ring
      | inl x =>
        have hnG : ∑ y:Fin k × Fin m,(3*K (Sum.inl x) (Sum.inl y)-K (Sum.inl x) (Sum.inl y) ^ 3)/2 *
            Svec (Sum.inl y) =
            1+((m-1:ℕ):ℝ)*((3*p-p ^ 3)/2)+((k-1:ℕ):ℝ)*((3*r-r ^ 3)/2) +
            (((k-1)*(m-1):ℕ):ℝ)*((3*s-s ^ 3)/2):=by
          simp only [K,q94,Svec,mul_one]
          have hEq : ∑ y:Fin k × Fin m,(3*q59 k m p r s x y-q59 k m p r s x y ^ 3)/2 =
              ∑ y:Fin k × Fin m,q59 k m ((3*p-p ^ 3)/2) ((3*r-r ^ 3)/2) ((3*s-s ^ 3)/2) x y:=by
            refine Finset.sum_congr rfl fun y _=>?_;simp only [q59];split_ifs <;> ring
          rw [hEq]
          exact q81 k m (by omega) (by omega) _ _ _ x
        rw [hnG]
        dsimp only [K,q94,Svec]
        have hEq4:(1+((m-1:ℕ):ℝ)*((3*p-p ^ 3)/2) +
            ((k-1:ℕ):ℝ)*((3*r-r ^ 3)/2) +
            (((k-1)*(m-1):ℕ):ℝ)*((3*s-s ^ 3)/2) +
            (3*w-w ^ 3)/2*(-(N0:ℝ)*(3*w-w ^ 3)/2)) =
            (4+2*((m-1:ℕ):ℝ)*(3*p-p ^ 3)+2*((k-1:ℕ):ℝ)*(3*r-r ^ 3) +
              2*(((k-1)*(m-1):ℕ):ℝ)*(3*s-s ^ 3)-((k*m:ℕ):ℝ)*(3*w-w ^ 3) ^ 2)/4:=by
          dsimp only [N0];ring
        rw [hEq4,heq0,zero_div]
  · exact q42 e K (q98 k m hk hm p r s w hps hrs hws)
lemma q102 (m:ℕ) (hm:3 ≤ m) (s q r b w:ℝ)
    (hp:1 < s+q/m∧s+q/m < 2) (hr:1 < r∧r < 2) (hs:1 < s∧s < 2) (hw:1 < w∧w < 2)
    (hw3:3 < w ^ 2) (hb:0 < b) (hbw:b < w) (hq:q < 0) (hrs:r < s) (hsw:s < w)
    (hdet:1+((m-1:ℕ):ℝ)*(s+q/m)+r+((m-1:ℕ):ℝ)*s-((2*m:ℕ):ℝ)*w ^ 2 ≠ 0)
    (hA:1+((m-1:ℕ):ℝ)*(s+q/m)-r-((m-1:ℕ):ℝ)*s ≠ 0)
    (hB:1-(s+q/m)+r-s ≠ 0)
    (hD:1-(s+q/m)-r+s ≠ 0)
    (hf0:(1/(m:ℝ))*(2+(3*r-r ^ 3)) +
      (1-1/(m:ℝ))*((3*(s+q/m)-(s+q/m) ^ 3)+(3*s-s ^ 3))-(3*w-w ^ 3) ^ 2=0)
    (hf1:b ^ 2*(3-(s+q/m) ^ 2-(s+q/m)*s-s ^ 2) -
      (2+1/(m:ℝ))*(2*(1-r)+(1-2*(1/(m:ℝ)))*q)=0)
    (hf2:b ^ 2*(3-r ^ 2-r*s-s ^ 2)-2*(2+1/(m:ℝ))*(1-(s+q/m))=0)
    (hf3:b ^ 2*(2-(3*(s+q/m)-(s+q/m) ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3)) -
      (2+1/(m:ℝ))*(1-(s+q/m)-r+s) ^ 2=0)
    (hf4:(1/(m:ℝ))*(1+r)+(1-1/(m:ℝ))*((s+q/m)+s) -
      2*w*(w-b)-(3*w-w ^ 3)*b=0) :
    ∃ K:ShapeMatrix (2*m),
      HasRegularMorley K∧NoReflection K:=by
  have hm0:(m:ℝ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ m),Nat.cast_one]
  let p:=s+q/m
  have hps:p ≠ s:=by
    intro h
    have:q/m=0:=by linarith
    exact hq.ne ((div_eq_zero_iff.mp this).resolve_right hm0)
  have hws:w ≠ s:=hsw.ne'
  have hdet' : 1+((m-1:ℕ):ℝ)*p+((2-1:ℕ):ℝ)*r+(((2-1)*(m-1):ℕ):ℝ)*s -
      ((2*m:ℕ):ℝ)*w ^ 2 ≠ 0:=by simpa [p] using hdet
  have hB' : 1-p+((2-1:ℕ):ℝ)*r-((2-1:ℕ):ℝ)*s ≠ 0:=by simpa [p] using hB
  refine q101 2 m le_rfl hm p r s w b hp hr hs hw hw3 hb hbw hps hrs.ne hws
    hdet' hA hB' hD ?_ ?_ ?_ ?_ ?_
  · dsimp [p]
    rw [show ((2-1:ℕ):ℝ)=1 by norm_num,show (((2-1)*(m-1):ℕ):ℝ)=(m:ℝ)-1 by simp [hm1],hm1]
    push_cast
    have hmul:=congrArg (fun x=>2*(m:ℝ)*x) hf0
    simp only [mul_zero] at hmul
    field_simp [hm0] at hmul ⊢
    linarith [hmul]
  · dsimp [p]
    rw [hm1]
    push_cast
    have hA_comb:=congrArg (fun x=>2*(m:ℝ)*x) hf3
    have h1_comb:=congrArg (fun x=>2*(m:ℝ)*q*x) hf1
    simp only [mul_zero] at hA_comb h1_comb
    have hsum:2*(m:ℝ)*(b ^ 2*(2-(3*(s+q/(m:ℝ))-(s+q/(m:ℝ)) ^ 3)-(3*r-r ^ 3) +
        (3*s-s ^ 3))-(2+1/(m:ℝ))*(1-(s+q/(m:ℝ))-r+s) ^ 2) +
      2*(m:ℝ)*q*(b ^ 2*(3-(s+q/(m:ℝ)) ^ 2-(s+q/(m:ℝ))*s-s ^ 2) -
        (2+1/(m:ℝ))*(2*(1-r)+(1-2*(1/(m:ℝ)))*q))=0:=by
      rw [hA_comb,h1_comb,add_zero]
    field_simp [hm0] at hsum ⊢
    linarith [hsum]
  · dsimp [p]
    rw [show ((2-1:ℕ):ℝ)=1 by norm_num]
    push_cast
    have hD_comb:=congrArg (fun x=>2*(m:ℝ)*x) hf3
    have h2_comb:=congrArg (fun x=>2*(r-s)*(2*(m:ℝ))*x) hf2
    simp only [mul_zero] at hD_comb h2_comb
    have hsum:2*(m:ℝ)*(b ^ 2*(2-(3*(s+q/(m:ℝ))-(s+q/(m:ℝ)) ^ 3)-(3*r-r ^ 3) +
        (3*s-s ^ 3))-(2+1/(m:ℝ))*(1-(s+q/(m:ℝ))-r+s) ^ 2) +
      2*(r-s)*(2*(m:ℝ))*(b ^ 2*(3-r ^ 2-r*s-s ^ 2)-2*(2+1/(m:ℝ))*(1-(s+q/(m:ℝ))))=0:=by
      rw [hD_comb,h2_comb,add_zero]
    field_simp [hm0] at hsum ⊢
    linarith [hsum]
  · dsimp [p]
    push_cast
    have hmul:=congrArg (fun x=>2*(m:ℝ)*x) hf3
    simp only [mul_zero] at hmul
    field_simp [hm0] at hmul ⊢
    linarith [hmul]
  · dsimp [p]
    rw [show ((2-1:ℕ):ℝ)=1 by norm_num,show (((2-1)*(m-1):ℕ):ℝ)=(m:ℝ)-1 by simp [hm1],hm1]
    push_cast
    have hmul:=congrArg (fun x=>2*(m:ℝ)*x) hf4
    simp only [mul_zero] at hmul
    field_simp [hm0] at hmul ⊢
    linarith [hmul]
def q103 (k m S Sc RInt:Nat) (x:List Int) (C:List (List Int)):Bool :=
  let pi:=x.getD 0 0;let ri:=x.getD 1 0;let si:=x.getD 2 0
  let wi:=x.getD 3 0;let bi:=x.getD 4 0
  let N0:=k*m;let N:=N0+1
  let p:=jVar 0 pi 0 5 S;let r:=jVar 1 ri 0 5 S;let s:=jVar 2 si 0 5 S
  let w:=jVar 3 wi 0 5 S;let b:=jVar 4 bi 0 5 S
  let one:=q19 (S:Int) 5;let two:=q19 (2*S:Int) 5;let four:=q19 (4*S:Int) 5
  let fj:=fun z:Jet=>jSub (q21 3 z) (jMul (jMul z z S 0 RInt) z S 0 RInt)
  let fp:=fj p;let fr:=fj r;let fs:=fj s;let fw:=fj w
  let b2:=jMul b b S 0 RInt
  let A:=jSub (jSub (jAdd one (q21 (m-1:Nat) p)) r) (q21 (m-1:Nat) s)
  let B:=jSub (jAdd (jSub one p) (q21 (k-1:Nat) r)) (q21 (k-1:Nat) s)
  let D:=jAdd (jSub (jSub one p) r) s
  let sig:=jAdd (jAdd one (q21 (m-1:Nat) p)) (jAdd (q21 (k-1:Nat) r) (q21 ((k-1)*(m-1):Nat) s))
  let h0_4:=jAdd (jAdd four (q21 (2*(m-1):Nat) fp))
    (jAdd (q21 (2*(k-1):Nat) fr) (q21 (2*(k-1)*(m-1):Nat) fs))
  let hA_2:=jSub (jSub (jAdd two (q21 (m-1:Nat) fp)) fr) (q21 (m-1:Nat) fs)
  let hB_2:=jSub (jAdd (jSub two fp) (q21 (k-1:Nat) fr)) (q21 (k-1:Nat) fs)
  let hD_2:=jAdd (jSub (jSub two fp) fr) fs
  let jets:=[
    jSub h0_4 (q21 (N0:Int) (jMul fw fw S 0 RInt)),
    jSub (q21 (N0:Int) (jMul b2 hA_2 S 0 RInt)) (q21 (2*N:Int) (jMul A A S 0 RInt)),
    jSub (q21 (N0:Int) (jMul b2 hB_2 S 0 RInt)) (q21 (2*N:Int) (jMul B B S 0 RInt)),
    jSub (q21 (N0:Int) (jMul b2 hD_2 S 0 RInt)) (q21 (2*N:Int) (jMul D D S 0 RInt)),
    jSub (jSub (q21 2 sig) (q21 (2*N0:Int) (jMul w (jSub w b) S 0 RInt))) (q21 (N0:Int) (jMul b fw S 0 RInt))
  ]
  let sig0:=(S:Int)+(m-1:Nat)*pi+(k-1:Nat)*ri+((k-1)*(m-1):Nat)*si
  let sigLo:=(S:Int)*(sig0-((N0-1:Nat):Int)*(RInt:Int))
  let sigHi:=(S:Int)*(sig0+((N0-1:Nat):Int)*(RInt:Int))
  let w2Lo:=(N0:Int)*(wi-RInt)*(wi-RInt)
  let w2Hi:=(N0:Int)*(wi+RInt)*(wi+RInt)
  decide (0 < S) && decide (2 ≤ k) && decide (3 ≤ m) &&
  q25 5 S Sc 0 RInt C jets &&
  decide ((S:Int) < pi-RInt) && decide (pi+(RInt:Int) < 2*S) &&
  decide ((S:Int) < ri-RInt) && decide (ri+(RInt:Int) < 2*S) &&
  decide ((S:Int) < si-RInt) && decide (si+(RInt:Int) < 2*S) &&
  decide ((S:Int) < wi-RInt) && decide (wi+(RInt:Int) < 2*S) &&
  decide ((RInt:Int) < bi) && decide (bi+(RInt:Int) < wi-RInt) &&
  decide (3*(S:Int)*S < (wi-RInt)*(wi-RInt)) &&
  decide (2*RInt < (pi-si).natAbs) && decide (2*RInt < (ri-si).natAbs) && decide (2*RInt < (wi-si).natAbs) &&
  decide (0 < sigLo) &&
  decide ((2*RInt:Nat) < sig0.natAbs) &&
  decide (q43 S 0 RInt A < A.val.natAbs) &&
  decide (q43 S 0 RInt B < B.val.natAbs) &&
  decide (q43 S 0 RInt D < D.val.natAbs) &&
  decide (sigHi < w2Lo∨w2Hi < sigLo)
lemma q104 (k m S Sc RInt:Nat) (x:List Int) (C:List (List Int))
    (hcert:q103 k m S Sc RInt x C=true) :
    ∃ K:ShapeMatrix (k*m),
      HasRegularMorley K∧NoReflection K:=by
  simp only [q103,Bool.and_eq_true,decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS0,hk⟩,hm⟩,hban⟩,hp1⟩,hp2⟩,hr1⟩,hr2⟩,hs1⟩,hs2⟩,hw1⟩,hw2⟩,
    hb1⟩,hbw1⟩,hw3i⟩,hps⟩,hrs⟩,hws⟩,_⟩,_⟩,hA⟩,hB⟩,hD⟩,hdeti⟩
  have hS:0 < S:=hS0
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  let pi:=x.getD 0 0;let ri:=x.getD 1 0;let si:=x.getD 2 0
  let wi:=x.getD 3 0;let bi:=x.getD 4 0
  let N0:=k*m;let N:=N0+1
  let jp:=jVar 0 pi 0 5 S;let jr:=jVar 1 ri 0 5 S;let js:=jVar 2 si 0 5 S
  let jw:=jVar 3 wi 0 5 S;let jb:=jVar 4 bi 0 5 S
  let one:=q19 (S:Int) 5;let two:=q19 (2*S:Int) 5;let four:=q19 (4*S:Int) 5
  let fj:=fun z:Jet=>jSub (q21 3 z) (jMul (jMul z z S 0 RInt) z S 0 RInt)
  let jfp:=fj jp;let jfr:=fj jr;let jfs:=fj js;let jfw:=fj jw
  let jb2:=jMul jb jb S 0 RInt
  let jA:=jSub (jSub (jAdd one (q21 (m-1:Nat) jp)) jr) (q21 (m-1:Nat) js)
  let jB:=jSub (jAdd (jSub one jp) (q21 (k-1:Nat) jr)) (q21 (k-1:Nat) js)
  let jD:=jAdd (jSub (jSub one jp) jr) js
  let jsig:=jAdd (jAdd one (q21 (m-1:Nat) jp)) (jAdd (q21 (k-1:Nat) jr) (q21 ((k-1)*(m-1):Nat) js))
  let jh0_4:=jAdd (jAdd four (q21 (2*(m-1):Nat) jfp))
    (jAdd (q21 (2*(k-1):Nat) jfr) (q21 (2*(k-1)*(m-1):Nat) jfs))
  let jhA_2:=jSub (jSub (jAdd two (q21 (m-1:Nat) jfp)) jfr) (q21 (m-1:Nat) jfs)
  let jhB_2:=jSub (jAdd (jSub two jfp) (q21 (k-1:Nat) jfr)) (q21 (k-1:Nat) jfs)
  let jhD_2:=jAdd (jSub (jSub two jfp) jfr) jfs
  let jets:=[
    jSub jh0_4 (q21 (N0:Int) (jMul jfw jfw S 0 RInt)),
    jSub (q21 (N0:Int) (jMul jb2 jhA_2 S 0 RInt)) (q21 (2*N:Int) (jMul jA jA S 0 RInt)),
    jSub (q21 (N0:Int) (jMul jb2 jhB_2 S 0 RInt)) (q21 (2*N:Int) (jMul jB jB S 0 RInt)),
    jSub (q21 (N0:Int) (jMul jb2 jhD_2 S 0 RInt)) (q21 (2*N:Int) (jMul jD jD S 0 RInt)),
    jSub (jSub (q21 2 jsig) (q21 (2*N0:Int) (jMul jw (jSub jw jb) S 0 RInt))) (q21 (N0:Int) (jMul jb jfw S 0 RInt))
  ]
  let fp_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun _ u=>(pi:ℝ)/S+u 0
  let fr_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun _ u=>(ri:ℝ)/S+u 1
  let fs_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun _ u=>(si:ℝ)/S+u 2
  let fw_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun _ u=>(wi:ℝ)/S+u 3
  let fb_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun _ u=>(bi:ℝ)/S+u 4
  have hvp:q56 S 0 RInt jp fp_fn:=by simpa [jp,fp_fn,Fin.val_zero] using q28 (m:=5) (hInt:=0) (RInt:=RInt) hS ⟨0,by decide⟩ pi 0
  have hvr:q56 S 0 RInt jr fr_fn:=by simpa [jr,fr_fn,Fin.val_one] using q28 (m:=5) (hInt:=0) (RInt:=RInt) hS ⟨1,by decide⟩ ri 0
  have hvs:q56 S 0 RInt js fs_fn:=by simpa [js,fs_fn] using q28 (m:=5) (hInt:=0) (RInt:=RInt) hS ⟨2,by decide⟩ si 0
  have hvw:q56 S 0 RInt jw fw_fn:=by simpa [jw,fw_fn] using q28 (m:=5) (hInt:=0) (RInt:=RInt) hS ⟨3,by decide⟩ wi 0
  have hvb:q56 S 0 RInt jb fb_fn:=by simpa [jb,fb_fn] using q28 (m:=5) (hInt:=0) (RInt:=RInt) hS ⟨4,by decide⟩ bi 0
  have hv1:q56 (m:=5) S 0 RInt one (fun _ _=>(1:ℝ)):=by
    have hv:=q26 (m:=5) (S:=S) (hInt:=0) (RInt:=RInt) (S:Int)
    simpa [one,hSR.ne'] using hv
  have hv2:q56 (m:=5) S 0 RInt two (fun _ _=>(2:ℝ)):=by
    convert q26 (m:=5) (S:=S) (hInt:=0) (RInt:=RInt) (2*(S:Int))
    push_cast;field_simp [hSR.ne']
  have hv4:q56 (m:=5) S 0 RInt four (fun _ _=>(4:ℝ)):=by
    convert q26 (m:=5) (S:=S) (hInt:=0) (RInt:=RInt) (4*(S:Int))
    push_cast;field_simp [hSR.ne']
  have hvfp:=q48 hS jp hvp
  have hvfr:=q48 hS jr hvr
  have hvfs:=q48 hS js hvs
  have hvfw:=q48 hS jw hvw
  have hvb2:=q36 hS hvb hvb
  have hvA:=q32 (q32 (q31 hv1 (q33 ((m-1:Nat):Int) hvp)) hvr)
    (q33 ((m-1:Nat):Int) hvs)
  have hvB:=q32 (q31 (q32 hv1 hvp) (q33 ((k-1:Nat):Int) hvr))
    (q33 ((k-1:Nat):Int) hvs)
  have hvD:=q31 (q32 (q32 hv1 hvp) hvr) hvs
  have hvsig:=q31 (q31 hv1 (q33 ((m-1:Nat):Int) hvp))
    (q31 (q33 ((k-1:Nat):Int) hvr) (q33 (((k-1)*(m-1):Nat):Int) hvs))
  have hvh0_4:=q31 (q31 hv4 (q33 (2*(m-1):Nat) hvfp))
    (q31 (q33 (2*(k-1):Nat) hvfr) (q33 (2*(k-1)*(m-1):Nat) hvfs))
  have hvhA_2:=q32 (q32 (q31 hv2 (q33 (m-1:Nat) hvfp)) hvfr)
    (q33 (m-1:Nat) hvfs)
  have hvhB_2:=q32 (q31 (q32 hv2 hvfp) (q33 (k-1:Nat) hvfr))
    (q33 (k-1:Nat) hvfs)
  have hvhD_2:=q31 (q32 (q32 hv2 hvfp) hvfr) hvfs
  let F:ℝ→(Fin 5→ℝ)→(Fin 5→ℝ):=fun d u i =>
    let p:=fp_fn d u;let r:=fr_fn d u;let s:=fs_fn d u;let w:=fw_fn d u;let b:=fb_fn d u
    let fp:=3*p-p ^ 3;let fr:=3*r-r ^ 3;let fs:=3*s-s ^ 3;let fw:=3*w-w ^ 3
    let A:=1+((m-1:ℕ):ℝ)*p-r-((m-1:ℕ):ℝ)*s
    let B:=1-p+((k-1:ℕ):ℝ)*r-((k-1:ℕ):ℝ)*s
    let D:=1-p-r+s
    let sig:=1+((m-1:ℕ):ℝ)*p+((k-1:ℕ):ℝ)*r+(((k-1)*(m-1):ℕ):ℝ)*s
    match i with
    | ⟨0,_⟩=>4+2*((m-1:ℕ):ℝ)*fp+2*((k-1:ℕ):ℝ)*fr +
        2*(((k-1)*(m-1):ℕ):ℝ)*fs-((N0:ℕ):ℝ)*fw ^ 2
    | ⟨1,_⟩=>((N0:ℕ):ℝ)*b ^ 2*(2+((m-1:ℕ):ℝ)*fp-fr-((m-1:ℕ):ℝ)*fs) -
        2*((N:ℕ):ℝ)*A ^ 2
    | ⟨2,_⟩=>((N0:ℕ):ℝ)*b ^ 2*(2-fp+((k-1:ℕ):ℝ)*fr-((k-1:ℕ):ℝ)*fs) -
        2*((N:ℕ):ℝ)*B ^ 2
    | ⟨3,_⟩=>((N0:ℕ):ℝ)*b ^ 2*(2-fp-fr+fs)-2*((N:ℕ):ℝ)*D ^ 2
    | ⟨4,_⟩=>2*sig-2*((N0:ℕ):ℝ)*w*(w-b)-((N0:ℕ):ℝ)*b*fw
  have hvalid : ∀ j:Fin 5,q56 S 0 RInt (jets.getD j default) (fun d u=>F d u j):=by
    intro j
    fin_cases j
    · have hres:=q32 hvh0_4 (q33 (N0:Int) (q36 hS hvfw hvfw))
      have hEq:(fun d u=>4+((2*(m-1):Nat):ℝ)*(3*fp_fn d u-fp_fn d u ^ 3) +
          (((2*(k-1):Nat):ℝ)*(3*fr_fn d u-fr_fn d u ^ 3) +
            ((2*(k-1)*(m-1):Nat):ℝ)*(3*fs_fn d u-fs_fn d u ^ 3)) -
          ((N0:Int):ℝ)*((3*fw_fn d u-fw_fn d u ^ 3)*(3*fw_fn d u-fw_fn d u ^ 3))) =
          fun d u=>F d u 0:=by
        funext d u;dsimp [F];push_cast;ring
      rw [← hEq];exact hres
    · have hres:=q32 (q33 (N0:Int) (q36 hS hvb2 hvhA_2))
        (q33 (2*N:Int) (q36 hS hvA hvA))
      have hEq:(fun d u=>((N0:Int):ℝ)*(fb_fn d u*fb_fn d u *
          (2+((m-1:Nat):ℝ)*(3*fp_fn d u-fp_fn d u ^ 3)-(3*fr_fn d u-fr_fn d u ^ 3) -
            ((m-1:Nat):ℝ)*(3*fs_fn d u-fs_fn d u ^ 3))) -
          ((2*N:Int):ℝ)*((1+((m-1:Nat):ℝ)*fp_fn d u-fr_fn d u-((m-1:Nat):ℝ)*fs_fn d u) *
            (1+((m-1:Nat):ℝ)*fp_fn d u-fr_fn d u-((m-1:Nat):ℝ)*fs_fn d u))) =
          fun d u=>F d u 1:=by
        funext d u;dsimp [F];push_cast;ring
      rw [← hEq];exact hres
    · have hres:=q32 (q33 (N0:Int) (q36 hS hvb2 hvhB_2))
        (q33 (2*N:Int) (q36 hS hvB hvB))
      have hEq:(fun d u=>((N0:Int):ℝ)*(fb_fn d u*fb_fn d u *
          (2-(3*fp_fn d u-fp_fn d u ^ 3)+((k-1:Nat):ℝ)*(3*fr_fn d u-fr_fn d u ^ 3) -
            ((k-1:Nat):ℝ)*(3*fs_fn d u-fs_fn d u ^ 3))) -
          ((2*N:Int):ℝ)*((1-fp_fn d u+((k-1:Nat):ℝ)*fr_fn d u-((k-1:Nat):ℝ)*fs_fn d u) *
            (1-fp_fn d u+((k-1:Nat):ℝ)*fr_fn d u-((k-1:Nat):ℝ)*fs_fn d u))) =
          fun d u=>F d u 2:=by
        funext d u;dsimp [F];push_cast;ring
      rw [← hEq];exact hres
    · have hres:=q32 (q33 (N0:Int) (q36 hS hvb2 hvhD_2))
        (q33 (2*N:Int) (q36 hS hvD hvD))
      have hEq:(fun d u=>((N0:Int):ℝ)*(fb_fn d u*fb_fn d u *
          (2-(3*fp_fn d u-fp_fn d u ^ 3)-(3*fr_fn d u-fr_fn d u ^ 3)+(3*fs_fn d u-fs_fn d u ^ 3))) -
          ((2*N:Int):ℝ)*((1-fp_fn d u-fr_fn d u+fs_fn d u) *
            (1-fp_fn d u-fr_fn d u+fs_fn d u))) =
          fun d u=>F d u 3:=by
        funext d u;dsimp [F];push_cast;ring
      rw [← hEq];exact hres
    · have hres:=q32 (q32 (q33 (2:Int) hvsig)
          (q33 (2*N0:Int) (q36 hS hvw (q32 hvw hvb))))
        (q33 (N0:Int) (q36 hS hvb hvfw))
      have hEq:(fun d u=>((2:Int):ℝ)*(1+((m-1:Nat):ℝ)*fp_fn d u +
            (((k-1:Nat):ℝ)*fr_fn d u+(((k-1)*(m-1):Nat):ℝ)*fs_fn d u)) -
          ((2*N0:Int):ℝ)*(fw_fn d u*(fw_fn d u-fb_fn d u)) -
          ((N0:Int):ℝ)*(fb_fn d u*(3*fw_fn d u-fw_fn d u ^ 3))) =
          fun d u=>F d u 4:=by
        funext d u;dsimp [F];push_cast;ring
      rw [← hEq];exact hres
  obtain ⟨u,hu,huF⟩:=q40 S Sc 0 RInt C jets F hban hvalid 0 (by simp)
  clear hvalid jets fj jfp jfr jfs jfw jh0_4 jhA_2 jhB_2 jhD_2 jsig jb2
    hvfp hvfr hvfs hvfw hvb2 hvh0_4 hvhA_2 hvhB_2 hvhD_2 hvsig hv1 hv2 hv4 hban
  have h0δ : |(0:ℝ)| ≤ ((0:Nat):ℝ)/(S:ℝ):=by simp
  have hp_b:=q47 hS hvp
    (by rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,q53 hS];dsimp [jp,jVar];omega) h0δ hu
  have hr_b:=q47 hS hvr
    (by rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,q53 hS];dsimp [jr,jVar];omega) h0δ hu
  have hs_b:=q47 hS hvs
    (by rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,q53 hS];dsimp [js,jVar];omega) h0δ hu
  have hw_b:=q47 hS hvw
    (by rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,q53 hS];dsimp [jw,jVar];omega) h0δ hu
  have hb_pos:=q45 hS hvb
    (by rw [decide_eq_true_eq,q53 hS];dsimp [jb,jVar];omega) h0δ hu
  have hbw:fb_fn 0 u < fw_fn 0 u:=by
    have h4:u 4 ≤ (RInt:ℝ)/S:=(abs_le.mp (q51 hu ⟨4,by decide⟩)).2
    have h3 : -((RInt:ℝ)/S) ≤ u 3:=(abs_le.mp (q51 hu ⟨3,by decide⟩)).1
    have hlt:((bi+(RInt:Int):Int):ℝ)/S < ((wi-RInt:Int):ℝ)/S :=
      div_lt_div_of_pos_right (by exact_mod_cast hbw1) hSR
    dsimp [fb_fn,fw_fn]
    push_cast at hlt
    rw [add_div,sub_div] at hlt
    linarith [h3,h4,hlt]
  have hw3:3 < fw_fn 0 u ^ 2:=by
    have hlo_pos:(0:ℝ) < ((wi-RInt:Int):ℝ)/S:=by
      have h1:(S:Int) < wi-RInt:=hw1
      exact div_pos (by exact_mod_cast (show (0:Int) < wi-RInt by omega)) hSR
    have hw_lo:((wi-RInt:Int):ℝ)/S ≤ fw_fn 0 u:=by
      have ha : -((RInt:ℝ)/S) ≤ u 3:=(abs_le.mp (q51 hu ⟨3,by decide⟩)).1
      dsimp [fw_fn];push_cast;rw [sub_div];linarith
    have h3s:3 < (((wi-RInt:Int):ℝ)/S) ^ 2:=by
      rw [div_pow,lt_div_iff₀ (pow_pos hSR 2)]
      have h3r:3*(S:ℝ)*S < ((wi-RInt:Int):ℝ)*((wi-RInt:Int):ℝ):=by exact_mod_cast hw3i
      linarith
    nlinarith [hw_lo,hlo_pos,h3s]
  have hps_ne:fp_fn 0 u-fs_fn 0 u ≠ 0 :=
    q44 hS (q32 hvp hvs)
      (by rw [decide_eq_true_eq,q54 hS];dsimp [jp,js,jSub,jVar];exact hps) h0δ hu
  have hrs_ne:fr_fn 0 u-fs_fn 0 u ≠ 0 :=
    q44 hS (q32 hvr hvs)
      (by rw [decide_eq_true_eq,q54 hS];dsimp [jr,js,jSub,jVar];exact hrs) h0δ hu
  have hws_ne:fw_fn 0 u-fs_fn 0 u ≠ 0 :=
    q44 hS (q32 hvw hvs)
      (by rw [decide_eq_true_eq,q54 hS];dsimp [jw,js,jSub,jVar];exact hws) h0δ hu
  have hA_ne:=q44 hS hvA (decide_eq_true_eq.mpr hA) h0δ hu
  have hB_ne:=q44 hS hvB (decide_eq_true_eq.mpr hB) h0δ hu
  have hD_ne:=q44 hS hvD (decide_eq_true_eq.mpr hD) h0δ hu
  have hdet_ne:1+((m-1:ℕ):ℝ)*fp_fn 0 u+((k-1:ℕ):ℝ)*fr_fn 0 u +
      (((k-1)*(m-1):ℕ):ℝ)*fs_fn 0 u-((k*m:ℕ):ℝ)*fw_fn 0 u ^ 2 ≠ 0:=by
    have hbp:=q87 (m:=5) hS 0 pi 0 h0δ hu
    have hbr:=q87 (m:=5) hS 1 ri 0 h0δ hu
    have hbs:=q87 (m:=5) hS 2 si 0 h0δ hu
    have hbw_iv:=q87 (m:=5) hS 3 wi 0 h0δ hu
    dsimp only [fp_fn,fr_fn,fs_fn,fw_fn] at hbp hbr hbs hbw_iv
    simp only [Int.natAbs_zero,Int.cast_zero,zero_mul,add_zero,Nat.zero_add,q52 hS] at hbp hbr hbs hbw_iv
    have hm1_nn:(0:ℝ) ≤ ((m-1:ℕ):ℝ):=Nat.cast_nonneg _
    have hk1_nn:(0:ℝ) ≤ ((k-1:ℕ):ℝ):=Nat.cast_nonneg _
    have hkm1_nn:(0:ℝ) ≤ (((k-1)*(m-1):ℕ):ℝ):=Nat.cast_nonneg _
    have hwp:(0:ℝ) ≤ ((wi-RInt:Int):ℝ)/S:=div_nonneg (by exact_mod_cast (by omega:0 ≤ wi-RInt)) hSR.le
    have hw2_lo:(((wi-RInt:Int):ℝ)/S) ^ 2 ≤ fw_fn 0 u ^ 2 :=
      pow_le_pow_left₀ hwp hbw_iv.1 2
    have hw2_hi:fw_fn 0 u ^ 2 ≤ (((wi+RInt:Int):ℝ)/S) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hw_b.1]) hbw_iv.2 2
    let sig0:=(S:Int)+(m-1:Nat)*pi+(k-1:Nat)*ri+((k-1)*(m-1):Nat)*si
    have hN0_eq:(m-1:ℕ)+(k-1:ℕ)+(k-1)*(m-1)=N0-1:=by
      dsimp only [N0]
      zify [show 1 ≤ k by omega,show 1 ≤ m by omega,show 1 ≤ k*m from Nat.mul_pos (by omega) (by omega)]
      ring
    have hN0_r:((m-1:ℕ):ℝ)+((k-1:ℕ):ℝ)+(((k-1)*(m-1):ℕ):ℝ)=((N0-1:ℕ):ℝ):=by
      exact_mod_cast hN0_eq
    have hsig_lo:(((sig0-((N0-1:Nat):Int)*(RInt:Int):Int):ℝ)/S) ≤
        1+((m-1:ℕ):ℝ)*fp_fn 0 u+((k-1:ℕ):ℝ)*fr_fn 0 u+(((k-1)*(m-1):ℕ):ℝ)*fs_fn 0 u:=by
      have h1:(((m-1:ℕ):ℝ)*(((pi-RInt:Int):ℝ)/S)) ≤ ((m-1:ℕ):ℝ)*fp_fn 0 u :=
        mul_le_mul_of_nonneg_left hbp.1 hm1_nn
      have h2:(((k-1:ℕ):ℝ)*(((ri-RInt:Int):ℝ)/S)) ≤ ((k-1:ℕ):ℝ)*fr_fn 0 u :=
        mul_le_mul_of_nonneg_left hbr.1 hk1_nn
      have h3:((((k-1)*(m-1):ℕ):ℝ)*(((si-RInt:Int):ℝ)/S)) ≤ (((k-1)*(m-1):ℕ):ℝ)*fs_fn 0 u :=
        mul_le_mul_of_nonneg_left hbs.1 hkm1_nn
      have hEq:(((sig0-((N0-1:Nat):Int)*(RInt:Int):Int):ℝ)/S) =
          1+((m-1:ℕ):ℝ)*(((pi-RInt:Int):ℝ)/S)+((k-1:ℕ):ℝ)*(((ri-RInt:Int):ℝ)/S) +
          (((k-1)*(m-1):ℕ):ℝ)*(((si-RInt:Int):ℝ)/S):=by
        dsimp [sig0];have hNr:=hN0_r;push_cast at hNr ⊢;rw [← hNr];field_simp [hSR.ne'];try ring
      linarith only [h1,h2,h3,hEq]
    have hsig_hi:1+((m-1:ℕ):ℝ)*fp_fn 0 u+((k-1:ℕ):ℝ)*fr_fn 0 u+(((k-1)*(m-1):ℕ):ℝ)*fs_fn 0 u ≤
        (((sig0+((N0-1:Nat):Int)*(RInt:Int):Int):ℝ)/S):=by
      have h1:((m-1:ℕ):ℝ)*fp_fn 0 u ≤ ((m-1:ℕ):ℝ)*(((pi+RInt:Int):ℝ)/S) :=
        mul_le_mul_of_nonneg_left hbp.2 hm1_nn
      have h2:((k-1:ℕ):ℝ)*fr_fn 0 u ≤ ((k-1:ℕ):ℝ)*(((ri+RInt:Int):ℝ)/S) :=
        mul_le_mul_of_nonneg_left hbr.2 hk1_nn
      have h3:(((k-1)*(m-1):ℕ):ℝ)*fs_fn 0 u ≤ (((k-1)*(m-1):ℕ):ℝ)*(((si+RInt:Int):ℝ)/S) :=
        mul_le_mul_of_nonneg_left hbs.2 hkm1_nn
      have hEq:(((sig0+((N0-1:Nat):Int)*(RInt:Int):Int):ℝ)/S) =
          1+((m-1:ℕ):ℝ)*(((pi+RInt:Int):ℝ)/S)+((k-1:ℕ):ℝ)*(((ri+RInt:Int):ℝ)/S) +
          (((k-1)*(m-1):ℕ):ℝ)*(((si+RInt:Int):ℝ)/S):=by
        dsimp [sig0];have hNr:=hN0_r;push_cast at hNr ⊢;rw [← hNr];field_simp [hSR.ne'];try ring
      linarith only [h1,h2,h3,hEq]
    have hkm_nn:(0:ℝ) ≤ (N0:ℝ):=Nat.cast_nonneg _
    rcases hdeti with hlt | hgt
    · apply ne_of_lt
      have hltR:((S:ℝ)*((sig0:ℝ)+((N0-1:ℕ):ℝ)*(RInt:ℝ))) <
          ((N0:ℝ)*((wi-RInt:Int):ℝ)*((wi-RInt:Int):ℝ)):=by exact_mod_cast hlt
      have hmid:((sig0+((N0-1:Nat):Int)*(RInt:Int):Int):ℝ)/S <
          (N0:ℝ)*((((wi-RInt:Int):ℝ)/S) ^ 2):=by
        rw [div_lt_iff₀ hSR]
        have hdiv:=div_lt_div_of_pos_right hltR hSR
        calc
          (((sig0+((N0-1:Nat):Int)*(RInt:Int):Int):ℝ))
            = ((S:ℝ)*((sig0:ℝ)+((N0-1:ℕ):ℝ)*(RInt:ℝ)))/S:=by
                push_cast;field_simp [hSR.ne']
          _ < ((N0:ℝ)*((wi-RInt:Int):ℝ)*((wi-RInt:Int):ℝ))/S:=hdiv
          _=(N0:ℝ)*((((wi-RInt:Int):ℝ)/S) ^ 2)*S:=by field_simp [hSR.ne']
      have hw_mul:=mul_le_mul_of_nonneg_left hw2_lo hkm_nn
      linarith only [hsig_hi,hmid,hw_mul]
    · apply ne_of_gt
      have hgtR:((N0:ℝ)*((wi+RInt:Int):ℝ)*((wi+RInt:Int):ℝ)) <
          ((S:ℝ)*((sig0:ℝ)-((N0-1:ℕ):ℝ)*(RInt:ℝ))):=by exact_mod_cast hgt
      have hmid:(N0:ℝ)*((((wi+RInt:Int):ℝ)/S) ^ 2) <
          ((sig0-((N0-1:Nat):Int)*(RInt:Int):Int):ℝ)/S:=by
        rw [lt_div_iff₀ hSR]
        calc
          (N0:ℝ)*((((wi+RInt:Int):ℝ)/S) ^ 2)*S
            = ((N0:ℝ)*((wi+RInt:Int):ℝ)*((wi+RInt:Int):ℝ))/S:=by field_simp [hSR.ne']
          _ < ((S:ℝ)*((sig0:ℝ)-((N0-1:ℕ):ℝ)*(RInt:ℝ)))/S:=div_lt_div_of_pos_right hgtR hSR
          _=((sig0-((N0-1:Nat):Int)*(RInt:Int):Int):ℝ):=by push_cast;field_simp [hSR.ne']
      have hw_mul:=mul_le_mul_of_nonneg_left hw2_hi hkm_nn
      linarith only [hsig_lo,hmid,hw_mul]
  have hf0:=congr_fun huF ⟨0,by norm_num⟩
  have hf1:=congr_fun huF ⟨1,by norm_num⟩
  have hf2:=congr_fun huF ⟨2,by norm_num⟩
  have hf3:=congr_fun huF ⟨3,by norm_num⟩
  have hf4:=congr_fun huF ⟨4,by norm_num⟩
  dsimp [F] at hf0 hf1 hf2 hf3 hf4
  exact q101 k m hk hm (fp_fn 0 u) (fr_fn 0 u) (fs_fn 0 u) (fw_fn 0 u) (fb_fn 0 u)
    hp_b hr_b hs_b hw_b hw3 hb_pos hbw (sub_ne_zero.mp hps_ne) (sub_ne_zero.mp hrs_ne)
    (sub_ne_zero.mp hws_ne) hdet_ne hA_ne hB_ne hD_ne hf0 hf1 hf2 hf3 hf4
def q105 (S Sc ea eb em h RInt:Nat) (xm v:List Int) (C:List (List Int)):Bool :=
  let n:=5
  let e:=q20 (em:Int) n S
  let s:=jVar 0 (xm.getD 0 0) (v.getD 0 0) n S
  let q:=jVar 1 (xm.getD 1 0) (v.getD 1 0) n S
  let r:=jVar 2 (xm.getD 2 0) (v.getD 2 0) n S
  let b:=jVar 3 (xm.getD 3 0) (v.getD 3 0) n S
  let w:=jVar 4 (xm.getD 4 0) (v.getD 4 0) n S
  let one:=q19 (S:Int) n;let two:=q19 (2*S:Int) n;let three:=q19 (3*S:Int) n
  let jm:=fun x y:Jet=>jMul x y S h RInt
  let fj:=fun z:Jet=>jSub (q21 3 z) (jm (jm z z) z)
  let p:=jAdd s (jm e q)
  let t:=jAdd two e
  let ome:=jSub one e
  let fp:=fj p;let fr:=fj r;let fs:=fj s;let fw:=fj w
  let b2:=jm b b
  let p2:=jm p p;let ps:=jm p s;let s2:=jm s s
  let r2:=jm r r;let rs:=jm r s
  let D:=jAdd (jSub (jSub one p) r) s
  let F0:=jSub (jAdd (jm e (jAdd two fr)) (jm ome (jAdd fp fs))) (jm fw fw)
  let F1:=jSub (jm b2 (jSub three (jAdd p2 (jAdd ps s2))))
    (jm t (jAdd (q21 2 (jSub one r)) (jm (jSub one (q21 2 e)) q)))
  let F2:=jSub (jm b2 (jSub three (jAdd r2 (jAdd rs s2))))
    (q21 2 (jm t (jSub one p)))
  let F3:=jSub (jm b2 (jAdd (jSub (jSub two fp) fr) fs)) (jm t (jm D D))
  let F4:=jSub (jSub (jAdd (jm e (jAdd one r)) (jm ome (jAdd p s))) (q21 2 (jm w (jSub w b)))) (jm fw b)
  let br:=fun idx:Nat=>(q14 ((v.getD idx 0).natAbs*h) S+RInt:Int)
  let sLo:=xm.getD 0 0-br 0;let sHi:=xm.getD 0 0+br 0
  let qLo:=xm.getD 1 0-br 1;let qHi:=xm.getD 1 0+br 1
  let rLo:=xm.getD 2 0-br 2;let rHi:=xm.getD 2 0+br 2
  let bLo:=xm.getD 3 0-br 3;let bHi:=xm.getD 3 0+br 3
  let wLo:=xm.getD 4 0-br 4;let wHi:=xm.getD 4 0+br 4
  let qMax:=max qLo.natAbs qHi.natAbs
  let pShift:=(q14 (qMax*eb) S:Int)
  let pLo:=if qLo < 0 then sLo-pShift else sLo
  let pHi:=if 0 < qHi then sHi+pShift else sHi
  let qNegShift:=(q14 (qLo.natAbs*eb) S:Int)
  let sigShift:=(q14 ((S+rHi).natAbs*eb) S:Int)
  decide (0 < S) && decide (ea ≤ em) && decide (em ≤ eb) &&
  decide (em-ea ≤ h) && decide (eb-em ≤ h) &&
  q25 5 S Sc h RInt C [F0,F1,F2,F3,F4] &&
  decide ((S:Int) < pLo) && decide (pHi < 2*S) &&
  decide ((S:Int) < rLo) && decide (rHi < 2*S) &&
  decide ((S:Int) < sLo) && decide (sHi < 2*S) &&
  decide ((S:Int) < wLo) && decide (wHi < 2*S) &&
  decide (0 < bLo) && decide (bHi < wLo) &&
  decide (3*(S:Int)*S < wLo*wLo) &&
  decide (qHi < 0) && decide (rHi < sLo) && decide (sHi < wLo) &&
  decide ((S:Int)+rHi-2*sLo+qNegShift < 0) &&
  decide ((S:Int)-rLo+qNegShift < 0) &&
  decide ((S:Int)+qHi-rLo+qNegShift < 0) &&
  decide (sigShift+pHi+sHi < (2*wLo*wLo)/(S:Int))
lemma q106 (m S eb:Nat) (hm:80 ≤ m) (hS:0 < S)
    (hhi:1/(m:ℝ) ≤ (eb:ℝ)/S)
    (sLo sHi qLo qHi rLo rHi bLo bHi wLo wHi:Int)
    (s q r b w:ℝ)
    (hbs:(sLo:ℝ)/S ≤ s∧s ≤ (sHi:ℝ)/S)
    (hbq:(qLo:ℝ)/S ≤ q∧q ≤ (qHi:ℝ)/S)
    (hbr:(rLo:ℝ)/S ≤ r∧r ≤ (rHi:ℝ)/S)
    (hbb:(bLo:ℝ)/S ≤ b∧b ≤ (bHi:ℝ)/S)
    (hbwv:(wLo:ℝ)/S ≤ w∧w ≤ (wHi:ℝ)/S)
    (hp_lo:(S:Int) < if qLo < 0 then sLo-(q14 (max qLo.natAbs qHi.natAbs*eb) S:Int) else sLo)
    (hp_hi:(if 0 < qHi then sHi+(q14 (max qLo.natAbs qHi.natAbs*eb) S:Int) else sHi) < 2*S)
    (hr_lo:(S:Int) < rLo) (hr_hi:rHi < 2*S)
    (hs_lo:(S:Int) < sLo) (hs_hi:sHi < 2*S)
    (hw_lo:(S:Int) < wLo) (hw_hi:wHi < 2*S)
    (hb_lo:0 < bLo) (hbw_i:bHi < wLo) (hw3_i:3*(S:Int)*S < wLo*wLo)
    (hq_hi:qHi < 0) (hrs_lt:rHi < sLo) (hsw_lt:sHi < wLo)
    (hB:(S:Int)+rHi-2*sLo+(q14 (qLo.natAbs*eb) S:Int) < 0)
    (hD:(S:Int)-rLo+(q14 (qLo.natAbs*eb) S:Int) < 0)
    (hA:(S:Int)+qHi-rLo+(q14 (qLo.natAbs*eb) S:Int) < 0)
    (hdet_i:(q14 ((S+rHi).natAbs*eb) S:Int) +
      (if 0 < qHi then sHi+(q14 (max qLo.natAbs qHi.natAbs*eb) S:Int) else sHi)+sHi <
      (2*wLo*wLo)/(S:Int))
    (hf0:(1/(m:ℝ))*(2+(3*r-r ^ 3)) +
      (1-1/(m:ℝ))*((3*(s+q/m)-(s+q/m) ^ 3)+(3*s-s ^ 3))-(3*w-w ^ 3) ^ 2=0)
    (hf1:b ^ 2*(3-(s+q/m) ^ 2-(s+q/m)*s-s ^ 2) -
      (2+1/(m:ℝ))*(2*(1-r)+(1-2*(1/(m:ℝ)))*q)=0)
    (hf2:b ^ 2*(3-r ^ 2-r*s-s ^ 2)-2*(2+1/(m:ℝ))*(1-(s+q/m))=0)
    (hf3:b ^ 2*(2-(3*(s+q/m)-(s+q/m) ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3)) -
      (2+1/(m:ℝ))*(1-(s+q/m)-r+s) ^ 2=0)
    (hf4:(1/(m:ℝ))*(1+r)+(1-1/(m:ℝ))*((s+q/m)+s) -
      2*w*(w-b)-(3*w-w ^ 3)*b=0) :
    ∃ K:ShapeMatrix (2*m),
      HasRegularMorley K∧NoReflection K:=by
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hm0:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
  have hqLo_le_qHi:qLo ≤ qHi:=by
    have h1:(qLo:ℝ)/S ≤ (qHi:ℝ)/S:=hbq.1.trans hbq.2
    have h2:(qLo:ℝ) ≤ (qHi:ℝ):=(div_le_div_iff_of_pos_right hSR).mp h1
    exact_mod_cast h2
  have hq_neg:q < 0:=lt_of_le_of_lt hbq.2 (div_neg_of_neg_of_pos (by exact_mod_cast hq_hi) hSR)
  have hrs_lt' : r < s:=by
    have hlt:(rHi:ℝ)/S < (sLo:ℝ)/S:=div_lt_div_of_pos_right (by exact_mod_cast hrs_lt) hSR
    linarith only [hbr.2,hbs.1,hlt]
  have hsw_lt' : s < w:=by
    have hlt:(sHi:ℝ)/S < (wLo:ℝ)/S:=div_lt_div_of_pos_right (by exact_mod_cast hsw_lt) hSR
    linarith only [hbs.2,hbwv.1,hlt]
  have hb_pos:0 < b:=lt_of_lt_of_le (div_pos (by exact_mod_cast hb_lo) hSR) hbb.1
  have hbw' : b < w:=by
    have hlt:(bHi:ℝ)/S < (wLo:ℝ)/S:=div_lt_div_of_pos_right (by exact_mod_cast hbw_i) hSR
    linarith only [hbb.2,hbwv.1,hlt]
  have hr_bnd:1 < r∧r < 2:=by
    have h1:1 < (rLo:ℝ)/S:=(one_lt_div hSR).mpr (by exact_mod_cast hr_lo)
    have h2:(rHi:ℝ)/S < 2:=(div_lt_iff₀ hSR).mpr (by exact_mod_cast hr_hi)
    exact ⟨lt_of_lt_of_le h1 hbr.1,lt_of_le_of_lt hbr.2 h2⟩
  have hs_bnd:1 < s∧s < 2:=by
    have h1:1 < (sLo:ℝ)/S:=(one_lt_div hSR).mpr (by exact_mod_cast hs_lo)
    have h2:(sHi:ℝ)/S < 2:=(div_lt_iff₀ hSR).mpr (by exact_mod_cast hs_hi)
    exact ⟨lt_of_lt_of_le h1 hbs.1,lt_of_le_of_lt hbs.2 h2⟩
  have hw_bnd:1 < w∧w < 2:=by
    have h1:1 < (wLo:ℝ)/S:=(one_lt_div hSR).mpr (by exact_mod_cast hw_lo)
    have h2:(wHi:ℝ)/S < 2:=(div_lt_iff₀ hSR).mpr (by exact_mod_cast hw_hi)
    exact ⟨lt_of_lt_of_le h1 hbwv.1,lt_of_le_of_lt hbwv.2 h2⟩
  have hw3' : 3 < w ^ 2:=by
    have h1:(0:ℝ) < (wLo:ℝ)/S:=div_pos (by exact_mod_cast (by omega:0 < wLo)) hSR
    have h2:3 < ((wLo:ℝ)/S) ^ 2:=by
      rw [div_pow,lt_div_iff₀ (pow_pos hSR 2)]
      have:3*(S:ℝ)*S < (wLo:ℝ)*(wLo:ℝ):=by exact_mod_cast hw3_i
      linarith only [this]
    have hpow:((wLo:ℝ)/S) ^ 2 ≤ w ^ 2:=pow_le_pow_left₀ h1.le hbwv.1 2
    exact lt_of_lt_of_le h2 hpow
  have hqneg_bound : -q ≤ (qLo.natAbs:ℝ)/S:=by
    have hl : -(qLo:ℝ) ≤ (qLo.natAbs:ℝ):=by rw [q0];exact neg_le_abs _
    have hl' : (-(qLo:ℝ))/S ≤ (qLo.natAbs:ℝ)/S:=div_le_div_of_nonneg_right hl hSR.le
    rw [neg_div] at hl'
    linarith only [hl',hbq.1]
  have hmq_bound:(1/(m:ℝ))*(-q) ≤ (q14 (qLo.natAbs*eb) S:ℝ)/S:=by
    calc
      (1/(m:ℝ))*(-q) ≤ ((eb:ℝ)/S)*((qLo.natAbs:ℝ)/S) :=
        mul_le_mul hhi hqneg_bound (neg_nonneg.mpr hq_neg.le) (div_nonneg (Nat.cast_nonneg _) hSR.le)
      _=((qLo.natAbs*eb:ℕ):ℝ)/S/S:=by push_cast;ring
      _ ≤ (q14 (qLo.natAbs*eb) S:ℝ)/S :=
        div_le_div_of_nonneg_right (q16 _ hS) hSR.le
  have hp_bnd:1 < s+q/m∧s+q/m < 2:=by
    have heq:q/(m:ℝ) = -((1/(m:ℝ))*(-q)):=by ring
    have hqmax_eb:(1/(m:ℝ))*(-q) ≤ (q14 (max qLo.natAbs qHi.natAbs*eb) S:ℝ)/S:=by
      have hle:qLo.natAbs*eb ≤ max qLo.natAbs qHi.natAbs*eb:=Nat.mul_le_mul_right eb (le_max_left _ _)
      have hdiv_le:q14 (qLo.natAbs*eb) S ≤ q14 (max qLo.natAbs qHi.natAbs*eb) S:=by
        have hadd:qLo.natAbs*eb+S-1 ≤ max qLo.natAbs qHi.natAbs*eb+S-1:=by omega
        simp only [q14];exact Nat.div_le_div_right hadd
      exact hmq_bound.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdiv_le) hSR.le)
    have hqlneg:qLo < 0:=by omega
    constructor
    · rw [if_pos hqlneg] at hp_lo
      have h1:(1:ℝ) < ((sLo-(q14 (max qLo.natAbs qHi.natAbs*eb) S:Int):Int):ℝ)/S :=
        (one_lt_div hSR).mpr (by exact_mod_cast hp_lo)
      push_cast at h1
      rw [sub_div] at h1
      linarith only [hbs.1,hqmax_eb,h1,heq]
    · have hqh_not : ¬ (0 < qHi):=by omega
      rw [if_neg hqh_not] at hp_hi
      have h2:(sHi:ℝ)/S < 2:=(div_lt_iff₀ hSR).mpr (by exact_mod_cast hp_hi)
      have hqm_neg:q/(m:ℝ) < 0:=div_neg_of_neg_of_pos hq_neg hm0
      linarith only [hbs.2,h2,hqm_neg]
  have hSdiv:(S:ℝ)/S=1:=div_self hSR.ne'
  have hD_neg:1-(s+q/m)-r+s < 0:=by
    have hlt:(((S:Int)-rLo+(q14 (qLo.natAbs*eb) S:Int):Int):ℝ)/S < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hD) hSR
    have hEqD:1-(s+q/m)-r+s=1-r+(1/(m:ℝ))*(-q):=by ring
    push_cast at hlt
    rw [add_div,sub_div,hSdiv] at hlt
    linarith only [hbr.1,hmq_bound,hlt,hEqD]
  have hB_neg:1-(s+q/m)+r-s < 0:=by
    have hlt:(((S:Int)+rHi-2*sLo+(q14 (qLo.natAbs*eb) S:Int):Int):ℝ)/S < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hB) hSR
    have hEqB:1-(s+q/m)+r-s=1+r-2*s+(1/(m:ℝ))*(-q):=by ring
    push_cast at hlt
    rw [add_div,sub_div,add_div,mul_div_assoc,hSdiv] at hlt
    linarith only [hbr.2,hbs.1,hmq_bound,hlt,hEqB]
  have hA_neg:1+((m-1:ℕ):ℝ)*(s+q/m)-r-((m-1:ℕ):ℝ)*s < 0:=by
    have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ m),Nat.cast_one]
    have hEqA:1+((m-1:ℕ):ℝ)*(s+q/m)-r-((m-1:ℕ):ℝ)*s =
        1+q-r+(1/(m:ℝ))*(-q):=by
      rw [hm1];field_simp [hm0.ne'];ring
    have hlt:(((S:Int)+qHi-rLo+(q14 (qLo.natAbs*eb) S:Int):Int):ℝ)/S < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hA) hSR
    push_cast at hlt
    rw [add_div,sub_div,add_div,hSdiv] at hlt
    linarith only [hbq.2,hbr.1,hmq_bound,hlt,hEqA]
  have hdet_ne:1+((m-1:ℕ):ℝ)*(s+q/m)+r+((m-1:ℕ):ℝ)*s-((2*m:ℕ):ℝ)*w ^ 2 ≠ 0:=by
    have hrLo_le_rHi:rLo ≤ rHi:=by
      exact_mod_cast (div_le_div_iff_of_pos_right hSR).mp (hbr.1.trans hbr.2)
    have hr_hi_pos:(0:Int) < (S:Int)+rHi:=by omega
    have h1rm_bound:(1+r)/(m:ℝ) ≤ (q14 ((S+rHi).natAbs*eb) S:ℝ)/S:=by
      have h1r_hi:1+r ≤ ((S+rHi:Int):ℝ)/S:=by
        push_cast;rw [add_div,hSdiv];linarith only [hbr.2]
      have hnat:((S+rHi:Int):ℝ)=((S+rHi).natAbs:ℝ):=by
        rw [← Int.cast_natCast ((S+rHi).natAbs),Int.natAbs_of_nonneg hr_hi_pos.le]
      have hmul:(1+r)*(1/(m:ℝ)) ≤ (((S+rHi).natAbs:ℝ)/S)*((eb:ℝ)/S):=by
        rw [← hnat]
        exact mul_le_mul h1r_hi hhi (div_nonneg zero_le_one hm0.le) (div_nonneg (by exact_mod_cast hr_hi_pos.le) hSR.le)
      calc
        (1+r)/(m:ℝ)=(1+r)*(1/(m:ℝ)):=by ring
        _ ≤ (((S+rHi).natAbs:ℝ)/S)*((eb:ℝ)/S):=hmul
        _=(((S+rHi).natAbs*eb:ℕ):ℝ)/S/S:=by push_cast;ring
        _ ≤ (q14 ((S+rHi).natAbs*eb) S:ℝ)/S :=
          div_le_div_of_nonneg_right (q16 _ hS) hSR.le
    have hps_sum:(s+q/m)+s ≤ ((sHi:ℝ)+(sHi:ℝ))/S:=by
      have hqm_neg:q/(m:ℝ) < 0:=div_neg_of_neg_of_pos hq_neg hm0
      rw [add_div]
      linarith only [hbs.2,hqm_neg]
    have hw2_lower:(((2*wLo*wLo)/(S:Int):Int):ℝ)/S ≤ 2*w ^ 2:=by
      have hdiv_le:(((2*wLo*wLo)/(S:Int):Int):ℝ)*(S:ℝ) ≤ (2*wLo*wLo:Int):=by
        exact_mod_cast Int.ediv_mul_le (2*wLo*wLo) (by exact_mod_cast hS.ne')
      have hw_lo_pos:(0:ℝ) < (wLo:ℝ)/S:=div_pos (by exact_mod_cast (by omega:0 < wLo)) hSR
      have h1:(((2*wLo*wLo)/(S:Int):Int):ℝ)/S ≤ 2*((wLo:ℝ)/S) ^ 2:=by
        rw [div_le_iff₀ hSR]
        calc
          (((2*wLo*wLo)/(S:Int):Int):ℝ)
            ≤ (2*(wLo:ℝ)*(wLo:ℝ))/S:=by
              rw [le_div_iff₀ hSR];exact_mod_cast hdiv_le
          _=2*((wLo:ℝ)/S) ^ 2*S:=by field_simp [hSR.ne']
      have hpow:((wLo:ℝ)/S) ^ 2 ≤ w ^ 2:=pow_le_pow_left₀ hw_lo_pos.le hbwv.1 2
      linarith only [h1,hpow]
    have hstrict:(1+r)/(m:ℝ)+((s+q/m)+s) < 2*w ^ 2:=by
      have hqh_not : ¬ (0 < qHi):=by omega
      rw [if_neg hqh_not] at hdet_i
      have hlt_i:((q14 ((S+rHi).natAbs*eb) S:Int):ℝ)+((sHi:ℝ)+(sHi:ℝ)) <
          (((2*wLo*wLo)/(S:Int):Int):ℝ):=by
        have:((q14 ((S+rHi).natAbs*eb) S:Int)+sHi+sHi:ℝ) <
            (((2*wLo*wLo)/(S:Int):Int):ℝ):=by exact_mod_cast hdet_i
        linarith only [this]
      have hlt_r:(q14 ((S+rHi).natAbs*eb) S:ℝ)/S+((sHi:ℝ)+(sHi:ℝ))/S <
          (((2*wLo*wLo)/(S:Int):Int):ℝ)/S:=by
        rw [← add_div];exact div_lt_div_of_pos_right hlt_i hSR
      linarith only [h1rm_bound,hps_sum,hw2_lower,hlt_r]
    have hm1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ m),Nat.cast_one]
    have hid:1+((m-1:ℕ):ℝ)*(s+q/m)+r+((m-1:ℕ):ℝ)*s =
        (m:ℝ)*((1+r)/(m:ℝ)+((s+q/m)+s))-((s+q/m)+s):=by
      rw [hm1];field_simp [hm0.ne'];ring
    apply ne_of_lt
    have hprod:(m:ℝ)*((1+r)/(m:ℝ)+((s+q/m)+s)) < (m:ℝ)*(2*w ^ 2) :=
      mul_lt_mul_of_pos_left hstrict hm0
    have hps_pos:0 < (s+q/m)+s:=by linarith only [hp_bnd.1,hs_bnd.1]
    rw [hid]
    have hm2:((2*m:ℕ):ℝ)=2*(m:ℝ):=by push_cast;ring
    rw [hm2]
    linarith only [hprod,hps_pos]
  exact q102 m (by omega) s q r b w hp_bnd hr_bnd hs_bnd hw_bnd hw3'
    hb_pos hbw' hq_neg hrs_lt' hsw_lt' hdet_ne hA_neg.ne hB_neg.ne hD_neg.ne hf0 hf1 hf2 hf3 hf4
lemma q107 (S Sc ea eb em h RInt:Nat) (xm v:List Int) (C:List (List Int))
    (hcert:q105 S Sc ea eb em h RInt xm v C=true)
    (m:ℕ) (hm:80 ≤ m)
    (hlo:(ea:ℝ)/(S:ℝ) ≤ 1/(m:ℝ))
    (hhi:1/(m:ℝ) ≤ (eb:ℝ)/(S:ℝ)) :
    ∃ K:ShapeMatrix (2*m),
      HasRegularMorley K∧NoReflection K:=by
  simp only [q105,Bool.and_eq_true,decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS,hea_em⟩,hem_eb⟩,h_ema⟩,h_ebm⟩,hban⟩,
    hp_lo⟩,hp_hi⟩,hr_lo⟩,hr_hi⟩,hs_lo⟩,hs_hi⟩,hw_lo⟩,hw_hi⟩,
    hb_lo⟩,hbw_i⟩,hw3_i⟩,hq_hi⟩,hrs_lt⟩,hsw_lt⟩,hB⟩,hD⟩,hA⟩,hdet_i⟩
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hm0:(0:ℝ) < (m:ℝ):=Nat.cast_pos.mpr (by omega)
  let δ : ℝ:=1/(m:ℝ)-(em:ℝ)/S
  have hδ : |δ| ≤ (h:ℝ)/S:=by
    rw [abs_le]
    have h1:(ea:ℝ)/S ≤ (em:ℝ)/S:=div_le_div_of_nonneg_right (Nat.cast_le.mpr hea_em) hSR.le
    have h2:(em:ℝ)/S ≤ (eb:ℝ)/S:=div_le_div_of_nonneg_right (Nat.cast_le.mpr hem_eb) hSR.le
    have h3:((em:ℝ)-(ea:ℝ))/S ≤ (h:ℝ)/S:=by
      rw [← Nat.cast_sub hea_em]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h_ema) hSR.le
    have h4:((eb:ℝ)-(em:ℝ))/S ≤ (h:ℝ)/S:=by
      rw [← Nat.cast_sub hem_eb]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h_ebm) hSR.le
    have hs1:((em:ℝ)-(ea:ℝ))/S=(em:ℝ)/S-(ea:ℝ)/S:=by ring
    have hs2:((eb:ℝ)-(em:ℝ))/S=(eb:ℝ)/S-(em:ℝ)/S:=by ring
    constructor <;> dsimp [δ] <;> linarith [h1,h2,h3,h4,hlo,hhi,hs1,hs2]
  let je:=q20 (em:Int) 5 S
  let js:=jVar 0 (xm.getD 0 0) (v.getD 0 0) 5 S
  let jq:=jVar 1 (xm.getD 1 0) (v.getD 1 0) 5 S
  let jr:=jVar 2 (xm.getD 2 0) (v.getD 2 0) 5 S
  let jb:=jVar 3 (xm.getD 3 0) (v.getD 3 0) 5 S
  let jw:=jVar 4 (xm.getD 4 0) (v.getD 4 0) 5 S
  let fe_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun d _=>(em:ℝ)/S+d
  let fs_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun d u=>((xm.getD 0 0:ℝ)+(v.getD 0 0:ℝ)*d)/S+u 0
  let fq_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun d u=>((xm.getD 1 0:ℝ)+(v.getD 1 0:ℝ)*d)/S+u 1
  let fr_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun d u=>((xm.getD 2 0:ℝ)+(v.getD 2 0:ℝ)*d)/S+u 2
  let fb_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun d u=>((xm.getD 3 0:ℝ)+(v.getD 3 0:ℝ)*d)/S+u 3
  let fw_fn:ℝ→(Fin 5→ℝ)→ℝ:=fun d u=>((xm.getD 4 0:ℝ)+(v.getD 4 0:ℝ)*d)/S+u 4
  have hve:q56 S h RInt je fe_fn:=by simpa [je,fe_fn] using q27 hS (em:Int)
  have hvs:q56 S h RInt js fs_fn:=by simpa [js,fs_fn,Fin.val_zero] using q28 (m:=5) (hInt:=h) (RInt:=RInt) hS ⟨0,by decide⟩ (xm.getD 0 0) (v.getD 0 0)
  have hvq:q56 S h RInt jq fq_fn:=by simpa [jq,fq_fn,Fin.val_one] using q28 (m:=5) (hInt:=h) (RInt:=RInt) hS ⟨1,by decide⟩ (xm.getD 1 0) (v.getD 1 0)
  have hvr:q56 S h RInt jr fr_fn:=by simpa [jr,fr_fn] using q28 (m:=5) (hInt:=h) (RInt:=RInt) hS ⟨2,by decide⟩ (xm.getD 2 0) (v.getD 2 0)
  have hvb:q56 S h RInt jb fb_fn:=by simpa [jb,fb_fn] using q28 (m:=5) (hInt:=h) (RInt:=RInt) hS ⟨3,by decide⟩ (xm.getD 3 0) (v.getD 3 0)
  have hvw:q56 S h RInt jw fw_fn:=by simpa [jw,fw_fn] using q28 (m:=5) (hInt:=h) (RInt:=RInt) hS ⟨4,by decide⟩ (xm.getD 4 0) (v.getD 4 0)
  have hv1:q56 (m:=5) S h RInt (q19 (S:Int) 5) (fun _ _=>(1:ℝ)):=by
    have hv:=q26 (m:=5) (S:=S) (hInt:=h) (RInt:=RInt) (S:Int)
    simpa [hSR.ne'] using hv
  have hv2:q56 (m:=5) S h RInt (q19 (2*(S:Int)) 5) (fun _ _=>(2:ℝ)):=by
    convert q26 (m:=5) (S:=S) (hInt:=h) (RInt:=RInt) (2*(S:Int))
    push_cast;field_simp [hSR.ne']
  have hv3:q56 (m:=5) S h RInt (q19 (3*(S:Int)) 5) (fun _ _=>(3:ℝ)):=by
    convert q26 (m:=5) (S:=S) (hInt:=h) (RInt:=RInt) (3*(S:Int))
    push_cast;field_simp [hSR.ne']
  let jm:=fun x y:Jet=>jMul x y S h RInt
  let fj:=fun z:Jet=>jSub (q21 3 z) (jm (jm z z) z)
  let jp:=jAdd js (jm je jq)
  let jt:=jAdd (q19 (2*S:Int) 5) je
  let jome:=jSub (q19 (S:Int) 5) je
  let jfp:=fj jp;let jfr:=fj jr;let jfs:=fj js;let jfw:=fj jw
  let jb2:=jm jb jb
  let jp2:=jm jp jp;let jps:=jm jp js;let js2:=jm js js
  let jr2:=jm jr jr;let jrs:=jm jr js
  let jD:=jAdd (jSub (jSub (q19 (S:Int) 5) jp) jr) js
  let jF0:=jSub (jAdd (jm je (jAdd (q19 (2*S:Int) 5) jfr)) (jm jome (jAdd jfp jfs))) (jm jfw jfw)
  let jF1:=jSub (jm jb2 (jSub (q19 (3*S:Int) 5) (jAdd jp2 (jAdd jps js2))))
    (jm jt (jAdd (q21 2 (jSub (q19 (S:Int) 5) jr)) (jm (jSub (q19 (S:Int) 5) (q21 2 je)) jq)))
  let jF2:=jSub (jm jb2 (jSub (q19 (3*S:Int) 5) (jAdd jr2 (jAdd jrs js2))))
    (q21 2 (jm jt (jSub (q19 (S:Int) 5) jp)))
  let jF3:=jSub (jm jb2 (jAdd (jSub (jSub (q19 (2*S:Int) 5) jfp) jfr) jfs)) (jm jt (jm jD jD))
  let jF4:=jSub (jSub (jAdd (jm je (jAdd (q19 (S:Int) 5) jr)) (jm jome (jAdd jp js)))
    (q21 2 (jm jw (jSub jw jb)))) (jm jfw jb)
  let fp_fn:=fun d u=>fs_fn d u+fe_fn d u*fq_fn d u
  let F:ℝ→(Fin 5→ℝ)→(Fin 5→ℝ):=fun d u i =>
    match i with
    | ⟨0,_⟩=>fe_fn d u*(2+(3*fr_fn d u-fr_fn d u ^ 3)) +
        (1-fe_fn d u)*((3*fp_fn d u-fp_fn d u ^ 3)+(3*fs_fn d u-fs_fn d u ^ 3)) -
        (3*fw_fn d u-fw_fn d u ^ 3) ^ 2
    | ⟨1,_⟩=>fb_fn d u ^ 2*(3-fp_fn d u ^ 2-fp_fn d u*fs_fn d u-fs_fn d u ^ 2) -
        (2+fe_fn d u)*(2*(1-fr_fn d u)+(1-2*fe_fn d u)*fq_fn d u)
    | ⟨2,_⟩=>fb_fn d u ^ 2*(3-fr_fn d u ^ 2-fr_fn d u*fs_fn d u-fs_fn d u ^ 2) -
        2*(2+fe_fn d u)*(1-fp_fn d u)
    | ⟨3,_⟩=>fb_fn d u ^ 2*(2-(3*fp_fn d u-fp_fn d u ^ 3)-(3*fr_fn d u-fr_fn d u ^ 3) +
        (3*fs_fn d u-fs_fn d u ^ 3))-(2+fe_fn d u)*(1-fp_fn d u-fr_fn d u+fs_fn d u) ^ 2
    | ⟨4,_⟩=>fe_fn d u*(1+fr_fn d u)+(1-fe_fn d u)*(fp_fn d u+fs_fn d u) -
        2*fw_fn d u*(fw_fn d u-fb_fn d u)-(3*fw_fn d u-fw_fn d u ^ 3)*fb_fn d u
  have hvp:q56 S h RInt jp fp_fn:=q31 hvs (q36 hS hve hvq)
  have hvt:=q31 hv2 hve
  have hvome:=q32 hv1 hve
  have hvfp:=q48 hS jp hvp
  have hvfr:=q48 hS jr hvr
  have hvfs:=q48 hS js hvs
  have hvfw:=q48 hS jw hvw
  have hvb2:=q36 hS hvb hvb
  have hvp2:=q36 hS hvp hvp
  have hvps:=q36 hS hvp hvs
  have hvs2:=q36 hS hvs hvs
  have hvr2:=q36 hS hvr hvr
  have hvrs:=q36 hS hvr hvs
  have hvD:=q31 (q32 (q32 hv1 hvp) hvr) hvs
  let jets:=[jF0,jF1,jF2,jF3,jF4]
  have hvalid : ∀ j:Fin 5,q56 S h RInt (jets.getD j default) (fun d u=>F d u j):=by
    intro j
    fin_cases j
    · have hres:=q32 (q31 (q36 hS hve (q31 hv2 hvfr)) (q36 hS hvome (q31 hvfp hvfs)))
        (q36 hS hvfw hvfw)
      have hEq:(fun d u=>fe_fn d u*(2+(3*fr_fn d u-fr_fn d u ^ 3)) +
          (1-fe_fn d u)*(3*fp_fn d u-fp_fn d u ^ 3+(3*fs_fn d u-fs_fn d u ^ 3)) -
          (3*fw_fn d u-fw_fn d u ^ 3)*(3*fw_fn d u-fw_fn d u ^ 3)) =
          fun d u=>F d u 0:=by funext d u;dsimp [F];ring
      rw [← hEq];exact hres
    · have ht1:=q36 hS hvb2 (q32 hv3 (q31 hvp2 (q31 hvps hvs2)))
      have ht2:=q36 hS hvt (q31 (q33 2 (q32 hv1 hvr))
        (q36 hS (q32 hv1 (q33 2 hve)) hvq))
      have hsub:=q32 ht1 ht2
      have hEq:(fun d u=>fb_fn d u*fb_fn d u*(3-(fp_fn d u*fp_fn d u+(fp_fn d u*fs_fn d u+fs_fn d u*fs_fn d u))) -
          (2+fe_fn d u)*(((2:Int):ℝ)*(1-fr_fn d u)+(1-((2:Int):ℝ)*fe_fn d u)*fq_fn d u)) =
          fun d u=>F d u 1:=by funext d u;dsimp [F];push_cast;ring
      rw [← hEq];exact hsub
    · have ht1:=q36 hS hvb2 (q32 hv3 (q31 hvr2 (q31 hvrs hvs2)))
      have ht2:=q33 2 (q36 hS hvt (q32 hv1 hvp))
      have hsub:=q32 ht1 ht2
      have hEq:(fun d u=>fb_fn d u*fb_fn d u*(3-(fr_fn d u*fr_fn d u+(fr_fn d u*fs_fn d u+fs_fn d u*fs_fn d u))) -
          ((2:Int):ℝ)*((2+fe_fn d u)*(1-fp_fn d u))) =
          fun d u=>F d u 2:=by funext d u;dsimp [F];push_cast;ring
      rw [← hEq];exact hsub
    · have ht1:=q36 hS hvb2 (q31 (q32 (q32 hv2 hvfp) hvfr) hvfs)
      have ht2:=q36 hS hvt (q36 hS hvD hvD)
      have hsub:=q32 ht1 ht2
      have hEq:(fun d u=>fb_fn d u*fb_fn d u*(2-(3*fp_fn d u-fp_fn d u ^ 3) -
          (3*fr_fn d u-fr_fn d u ^ 3)+(3*fs_fn d u-fs_fn d u ^ 3)) -
          (2+fe_fn d u)*((1-fp_fn d u-fr_fn d u+fs_fn d u)*(1-fp_fn d u-fr_fn d u+fs_fn d u))) =
          fun d u=>F d u 3:=by funext d u;dsimp [F];push_cast;ring
      rw [← hEq];exact hsub
    · have ht1:=q31 (q36 hS hve (q31 hv1 hvr)) (q36 hS hvome (q31 hvp hvs))
      have ht2:=q33 2 (q36 hS hvw (q32 hvw hvb))
      have ht3:=q36 hS hvfw hvb
      have hsub:=q32 (q32 ht1 ht2) ht3
      have hEq:(fun d u=>fe_fn d u*(1+fr_fn d u)+(1-fe_fn d u)*(fp_fn d u+fs_fn d u) -
          ((2:Int):ℝ)*(fw_fn d u*(fw_fn d u-fb_fn d u))-(3*fw_fn d u-fw_fn d u ^ 3)*fb_fn d u) =
          fun d u=>F d u 4:=by funext d u;dsimp [F];push_cast;ring
      rw [← hEq];exact hsub
  obtain ⟨u,hu,huF⟩:=q40 S Sc h RInt C jets F hban hvalid δ hδ
  have he_eq:fe_fn δ u=1/(m:ℝ):=by dsimp [fe_fn,δ];ring
  set s:=fs_fn δ u
  set q:=fq_fn δ u
  set r:=fr_fn δ u
  set b:=fb_fn δ u
  set w:=fw_fn δ u
  have hbs:=q87 (m:=5) hS 0 (xm.getD 0 0) (v.getD 0 0) hδ hu
  have hbq:=q87 (m:=5) hS 1 (xm.getD 1 0) (v.getD 1 0) hδ hu
  have hbr:=q87 (m:=5) hS 2 (xm.getD 2 0) (v.getD 2 0) hδ hu
  have hbb:=q87 (m:=5) hS 3 (xm.getD 3 0) (v.getD 3 0) hδ hu
  have hbwv:=q87 (m:=5) hS 4 (xm.getD 4 0) (v.getD 4 0) hδ hu
  have hpeq:fp_fn δ u=s+q/(m:ℝ):=by dsimp [fp_fn,s,q];rw [he_eq];ring
  have hf0:(1/(m:ℝ))*(2+(3*r-r ^ 3)) +
      (1-1/(m:ℝ))*((3*(s+q/m)-(s+q/m) ^ 3)+(3*s-s ^ 3))-(3*w-w ^ 3) ^ 2=0:=by
    have h0:=congr_fun huF ⟨0,by norm_num⟩
    dsimp only [F] at h0;rw [he_eq,hpeq] at h0;exact h0
  have hf1:b ^ 2*(3-(s+q/m) ^ 2-(s+q/m)*s-s ^ 2) -
      (2+1/(m:ℝ))*(2*(1-r)+(1-2*(1/(m:ℝ)))*q)=0:=by
    have h1:=congr_fun huF ⟨1,by norm_num⟩
    dsimp only [F] at h1;rw [he_eq,hpeq] at h1;exact h1
  have hf2:b ^ 2*(3-r ^ 2-r*s-s ^ 2)-2*(2+1/(m:ℝ))*(1-(s+q/m))=0:=by
    have h2:=congr_fun huF ⟨2,by norm_num⟩
    dsimp only [F] at h2;rw [he_eq,hpeq] at h2;exact h2
  have hf3:b ^ 2*(2-(3*(s+q/m)-(s+q/m) ^ 3)-(3*r-r ^ 3)+(3*s-s ^ 3)) -
      (2+1/(m:ℝ))*(1-(s+q/m)-r+s) ^ 2=0:=by
    have h3:=congr_fun huF ⟨3,by norm_num⟩
    dsimp only [F] at h3;rw [he_eq,hpeq] at h3;exact h3
  have hf4:(1/(m:ℝ))*(1+r)+(1-1/(m:ℝ))*((s+q/m)+s) -
      2*w*(w-b)-(3*w-w ^ 3)*b=0:=by
    have h4:=congr_fun huF ⟨4,by norm_num⟩
    dsimp only [F] at h4;rw [he_eq,hpeq] at h4;exact h4
  let br:=fun idx:Nat=>(q14 ((v.getD idx 0).natAbs*h) S+RInt:Int)
  change ((xm.getD 0 0-br 0:Int):ℝ)/S ≤ s∧s ≤ ((xm.getD 0 0+br 0:Int):ℝ)/S at hbs
  change ((xm.getD 1 0-br 1:Int):ℝ)/S ≤ q∧q ≤ ((xm.getD 1 0+br 1:Int):ℝ)/S at hbq
  change ((xm.getD 2 0-br 2:Int):ℝ)/S ≤ r∧r ≤ ((xm.getD 2 0+br 2:Int):ℝ)/S at hbr
  change ((xm.getD 3 0-br 3:Int):ℝ)/S ≤ b∧b ≤ ((xm.getD 3 0+br 3:Int):ℝ)/S at hbb
  change ((xm.getD 4 0-br 4:Int):ℝ)/S ≤ w∧w ≤ ((xm.getD 4 0+br 4:Int):ℝ)/S at hbwv
  clear_value s q r b w
  clear hvalid jets jF0 jF1 jF2 jF3 jF4 jD jr2 jrs jp2 jps js2 jb2 jfp jfr jfs jfw jome jt jp
    hv1 hv2 hv3 hvp hvt hvome hvfp hvfr hvfs hvfw hvb2 hvp2 hvps hvs2 hvr2 hvrs hvD hve hvs hvq hvr hvb hvw
    je js jq jr jb jw jm fj hban δ hδ u hu huF F he_eq hpeq fp_fn fe_fn fs_fn fq_fn fr_fn fb_fn fw_fn
  exact q106 m S eb hm hS hhi
    (xm.getD 0 0-br 0) (xm.getD 0 0+br 0)
    (xm.getD 1 0-br 1) (xm.getD 1 0+br 1)
    (xm.getD 2 0-br 2) (xm.getD 2 0+br 2)
    (xm.getD 3 0-br 3) (xm.getD 3 0+br 3)
    (xm.getD 4 0-br 4) (xm.getD 4 0+br 4)
    s q r b w hbs hbq hbr hbb hbwv
    hp_lo hp_hi hr_lo hr_hi hs_lo hs_hi hw_lo hw_hi hb_lo hbw_i hw3_i hq_hi hrs_lt hsw_lt hB hD hA hdet_i
    hf0 hf1 hf2 hf3 hf4
lemma q108 (S Sc:Nat) (hS:0 < S) (ivs:List TailIv)
    (hcov:q90 S 80 ivs=true)
    (hall:ivs.all (fun iv=>q105 S Sc iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true)
    (m:ℕ) (hm:80 ≤ m) :
    ∃ K:ShapeMatrix (2*m),
      HasRegularMorley K∧NoReflection K:=by
  obtain ⟨iv,hiv,hlo,hhi⟩:=q92 S 80 hS (by norm_num) ivs hcov m hm
  rw [List.all_eq_true] at hall
  exact q107 S Sc iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C (hall iv hiv) m hm hlo hhi
end FamilyApex
section FamilyRookMinus1
def q109 (a b:ℕ) (pG rG sG pR rC uRG vRG uCG vCG wRC:ℝ) :
    Matrix ((Fin a × Fin b) ⊕ Fin b ⊕ Fin a) ((Fin a × Fin b) ⊕ Fin b ⊕ Fin a) ℝ :=
  fun x y =>
    match x,y with
    | Sum.inl (i1,j1),Sum.inl (i2,j2) =>
        if i1=i2 then (if j1=j2 then 1 else pG)
        else (if j1=j2 then rG else sG)
    | Sum.inl (_,j1),Sum.inr (Sum.inl j2)=>if j1=j2 then uRG else vRG
    | Sum.inl (i1,_),Sum.inr (Sum.inr i2)=>if i1=i2 then uCG else vCG
    | Sum.inr (Sum.inl j1),Sum.inl (_,j2)=>if j1=j2 then uRG else vRG
    | Sum.inr (Sum.inl j1),Sum.inr (Sum.inl j2)=>if j1=j2 then 1 else pR
    | Sum.inr (Sum.inl _),Sum.inr (Sum.inr _)=>wRC
    | Sum.inr (Sum.inr i1),Sum.inl (i2,_)=>if i1=i2 then uCG else vCG
    | Sum.inr (Sum.inr _),Sum.inr (Sum.inl _)=>wRC
    | Sum.inr (Sum.inr i1),Sum.inr (Sum.inr i2)=>if i1=i2 then 1 else rC
lemma q110 (a b:ℕ) (pG rG sG pR rC uRG vRG uCG vCG wRC:ℝ)
    (x y:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a) :
    q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC x y =
    q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC y x:=by
  rcases x with ⟨i1,j1⟩ | j1 | i1 <;> rcases y with ⟨i2,j2⟩ | j2 | i2 <;>
    simp only [q109] <;> split_ifs <;> simp_all
lemma q111 (a b:ℕ) (pG rG sG pR rC uRG vRG uCG vCG wRC:ℝ)
    (x:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a) :
    q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC x x=1:=by
  rcases x with ⟨i,j⟩ | j | i <;> simp [q109]
lemma q112 (a b:ℕ) (pG rG sG pR rC uRG vRG uCG vCG wRC:ℝ)
    (hpG:1 < pG∧pG < 2) (hrG:1 < rG∧rG < 2) (hsG:1 < sG∧sG < 2)
    (hpR:1 < pR∧pR < 2) (hrC:1 < rC∧rC < 2)
    (huRG:1 < uRG∧uRG < 2) (hvRG:1 < vRG∧vRG < 2)
    (huCG:1 < uCG∧uCG < 2) (hvCG:1 < vCG∧vCG < 2)
    (hwRC:1 < wRC∧wRC < 2)
    (x y:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a) (hxy:x ≠ y) :
    1 < q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC x y ∧
    q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC x y < 2:=by
  rcases x with ⟨i1,j1⟩ | j1 | i1 <;> rcases y with ⟨i2,j2⟩ | j2 | i2 <;>
    simp only [q109]
  · by_cases hi:i1=i2
    · by_cases hj:j1=j2
      · subst hi hj;exact absurd rfl hxy
      · simp [hi,hj,hpG]
    · by_cases hj:j1=j2
      · simp [hi,hj,hrG]
      · simp [hi,hj,hsG]
  · split_ifs <;> assumption
  · split_ifs <;> assumption
  · split_ifs <;> assumption
  · have hj:j1 ≠ j2:=fun h=>hxy (by simp [h])
    simp [hj,hpR]
  · exact hwRC
  · split_ifs <;> assumption
  · exact hwRC
  · have hi:i1 ≠ i2:=fun h=>hxy (by simp [h])
    simp [hi,hrC]
lemma q113 (a b:ℕ) (ha:3 ≤ a) (hb:3 ≤ b)
    (pG rG sG pR rC uRG vRG uCG vCG wRC:ℝ)
    (huvR:uRG ≠ vRG) (huvC:uCG ≠ vCG) (hpvR:pG ≠ vRG)
    (hrvC:rG ≠ vCG) (huRvC:uRG ≠ vCG) :
    ∀ x y:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a,x ≠ y →
      ∃ z:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a,z ≠ x∧z ≠ y ∧
        q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC x z ≠
        q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC y z:=by
  have ex1a : ∀ i:Fin a,∃ i' : Fin a,i' ≠ i:=fun i =>
    if h:i=⟨0,by omega⟩ then ⟨⟨1,by omega⟩,by simp [h,Fin.ext_iff]⟩
    else ⟨⟨0,by omega⟩,Ne.symm h⟩
  have ex2b : ∀ j1 j2:Fin b,∃ j3:Fin b,j3 ≠ j1∧j3 ≠ j2:=by
    intro j1 j2
    by_cases h0:j1.1 ≠ 0∧j2.1 ≠ 0
    · exact ⟨⟨0,by omega⟩,fun h=>h0.1 (congrArg Fin.val h).symm,fun h=>h0.2 (congrArg Fin.val h).symm⟩
    · by_cases h1:j1.1 ≠ 1∧j2.1 ≠ 1
      · exact ⟨⟨1,by omega⟩,fun h=>h1.1 (congrArg Fin.val h).symm,fun h=>h1.2 (congrArg Fin.val h).symm⟩
      · refine ⟨⟨2,by omega⟩,?_,?_⟩ <;> intro heq <;>
          have hv:=congrArg Fin.val heq <;> dsimp only at hv <;> omega
  have ex2a : ∀ i1 i2:Fin a,∃ i3:Fin a,i3 ≠ i1∧i3 ≠ i2:=by
    intro i1 i2
    by_cases h0:i1.1 ≠ 0∧i2.1 ≠ 0
    · exact ⟨⟨0,by omega⟩,fun h=>h0.1 (congrArg Fin.val h).symm,fun h=>h0.2 (congrArg Fin.val h).symm⟩
    · by_cases h1:i1.1 ≠ 1∧i2.1 ≠ 1
      · exact ⟨⟨1,by omega⟩,fun h=>h1.1 (congrArg Fin.val h).symm,fun h=>h1.2 (congrArg Fin.val h).symm⟩
      · refine ⟨⟨2,by omega⟩,?_,?_⟩ <;> intro heq <;>
          have hv:=congrArg Fin.val heq <;> dsimp only at hv <;> omega
  intro x y hxy
  rcases x with ⟨i1,j1⟩ | j1 | i1 <;> rcases y with ⟨i2,j2⟩ | j2 | i2
  · by_cases hi:i1=i2
    · have hj:j1 ≠ j2:=fun h=>hxy (by simp [hi,h])
      refine ⟨Sum.inr (Sum.inl j1),by simp,by simp,?_⟩
      simp only [q109,if_pos rfl,if_neg (Ne.symm hj)]
      exact huvR
    · refine ⟨Sum.inr (Sum.inr i1),by simp,by simp,?_⟩
      simp only [q109,if_pos rfl,if_neg (Ne.symm hi)]
      exact huvC
  · obtain ⟨j3,hj31,hj32⟩:=ex2b j1 j2
    refine ⟨Sum.inl (i1,j3),by simp [hj31],by simp,?_⟩
    simp only [q109,if_pos rfl,if_neg (Ne.symm hj31),if_neg (Ne.symm hj32)]
    exact hpvR
  · obtain ⟨i3,hi31,hi32⟩:=ex2a i1 i2
    refine ⟨Sum.inl (i3,j1),by simp [hi31],by simp,?_⟩
    simp only [q109,if_neg (Ne.symm hi31),if_pos rfl,if_neg (Ne.symm hi32)]
    exact hrvC
  · obtain ⟨j3,hj31,hj32⟩:=ex2b j2 j1
    refine ⟨Sum.inl (i2,j3),by simp,by simp [hj31],?_⟩
    simp only [q109,if_neg (Ne.symm hj32),if_pos rfl,if_neg (Ne.symm hj31)]
    exact hpvR.symm
  · have hj:j1 ≠ j2:=fun h=>hxy (by simp [h])
    refine ⟨Sum.inl (⟨0,by omega⟩,j1),by simp,by simp,?_⟩
    simp only [q109,if_pos rfl,if_neg (Ne.symm hj)]
    exact huvR
  · obtain ⟨i',hi'⟩:=ex1a i2
    refine ⟨Sum.inl (i',j1),by simp,by simp,?_⟩
    simp only [q109,if_pos rfl,if_neg (Ne.symm hi')]
    exact huRvC
  · obtain ⟨i3,hi31,hi32⟩:=ex2a i2 i1
    refine ⟨Sum.inl (i3,j2),by simp,by simp [hi31],?_⟩
    simp only [q109,if_neg (Ne.symm hi32),if_neg (Ne.symm hi31),if_pos rfl]
    exact hrvC.symm
  · obtain ⟨i',hi'⟩:=ex1a i1
    refine ⟨Sum.inl (i',j2),by simp,by simp,?_⟩
    simp only [q109,if_neg (Ne.symm hi'),if_pos rfl]
    exact huRvC.symm
  · have hi:i1 ≠ i2:=fun h=>hxy (by simp [h])
    refine ⟨Sum.inl (i1,⟨0,by omega⟩),by simp,by simp,?_⟩
    simp only [q109,if_pos rfl,if_neg (Ne.symm hi)]
    exact huvC
lemma q114 (a b:ℕ) (ha:1 ≤ a) (hb:1 ≤ b)
    (pG rG sG pR rC uRG vRG uCG vCG wRC:ℝ)
    (hdetK0 :
      let cR:=uRG+((b-1:ℕ):ℝ)*vRG
      let cC:=uCG+((a-1:ℕ):ℝ)*vCG
      let k00:=1+((b-1:ℕ):ℝ)*pG+((a-1:ℕ):ℝ)*rG+(((a-1)*(b-1):ℕ):ℝ)*sG
      let k01:=(a:ℝ)*cR
      let k02:=(b:ℝ)*cC
      let k10:=cR
      let k11:=1+((b-1:ℕ):ℝ)*pR
      let k12:=(b:ℝ)*wRC
      let k20:=cC
      let k21:=(a:ℝ)*wRC
      let k22:=1+((a-1:ℕ):ℝ)*rC
      k00*(k11*k22-k12*k21)-k01*(k10*k22-k12*k20)+k02*(k10*k21-k11*k20) ≠ 0)
    (hdetKa :
      (1+((b-1:ℕ):ℝ)*pG-rG-((b-1:ℕ):ℝ)*sG)*(1-rC) -
        ((b:ℝ)*(uCG-vCG))*(uCG-vCG) ≠ 0)
    (hdetKb :
      (1-pG+((a-1:ℕ):ℝ)*rG-((a-1:ℕ):ℝ)*sG)*(1-pR) -
        ((a:ℝ)*(uRG-vRG))*(uRG-vRG) ≠ 0)
    (hkD:1-pG-rG+sG ≠ 0)
    (v:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a→ℝ)
    (hv:(q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC).mulVec v=0):v=0:=by
  let vG:Fin a→Fin b→ℝ:=fun i j=>v (Sum.inl (i,j))
  let vR:Fin b→ℝ:=fun j=>v (Sum.inr (Sum.inl j))
  let vC:Fin a→ℝ:=fun i=>v (Sum.inr (Sum.inr i))
  let SR:ℝ:=∑ j:Fin b,vR j
  let SC:ℝ:=∑ i:Fin a,vC i
  let rowG:Fin a→ℝ:=fun i=>∑ j:Fin b,vG i j
  let colG:Fin b→ℝ:=fun j=>∑ i:Fin a,vG i j
  let TG:ℝ:=∑ x:Fin a × Fin b,vG x.1 x.2
  have hTG_row:TG=∑ i:Fin a,rowG i:=by
    dsimp [TG,rowG];rw [Fintype.sum_prod_type]
  have hTG_col:TG=∑ j:Fin b,colG j:=by
    dsimp [TG,colG];rw [Fintype.sum_prod_type_right]
  have hG_eq : ∀ i:Fin a,∀ j:Fin b,
      (1-pG-rG+sG)*vG i j+(pG-sG)*rowG i+(rG-sG)*colG j+sG*TG +
      (uRG-vRG)*vR j+vRG*SR+(uCG-vCG)*vC i+vCG*SC=0:=by
    intro i j
    have h0:=congr_fun hv (Sum.inl (i,j))
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at h0
    have h1 : ∑ x:Fin a × Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inl (i,j)) (Sum.inl x)*v (Sum.inl x) =
        (1-pG-rG+sG)*vG i j+(pG-sG)*rowG i+(rG-sG)*colG j+sG*TG:=by
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ i' : Fin a,∀ j' : Fin b,
          q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inl (i,j)) (Sum.inl (i',j'))*vG i' j' =
          (if i'=i∧j'=j then (1-pG-rG+sG)*vG i' j' else 0) +
          (if i'=i then (pG-sG)*vG i' j' else 0) +
          (if j'=j then (rG-sG)*vG i' j' else 0)+sG*vG i' j':=by
        intro i' j'
        simp only [q109]
        by_cases hi:i=i' <;> by_cases hj:j=j'
        · subst hi hj;simp;ring
        · subst hi;simp [hj,Ne.symm hj];ring
        · subst hj;simp [hi,Ne.symm hi];ring
        · simp [hi,Ne.symm hi,hj,Ne.symm hj]
      change ∑ i' : Fin a,∑ j' : Fin b,
        q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inl (i,j)) (Sum.inl (i',j'))*vG i' j'=_
      simp_rw [hsplit,Finset.sum_add_distrib]
      have s1 : ∑ i' : Fin a,∑ j' : Fin b,(if i'=i∧j'=j then (1-pG-rG+sG)*vG i' j' else 0) =
          (1-pG-rG+sG)*vG i j:=by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj';simp [hj']
          · simp
        · intro i' _ hi';simp [hi']
        · simp
      have s2 : ∑ i' : Fin a,∑ j' : Fin b,(if i'=i then (pG-sG)*vG i' j' else 0) =
          (pG-sG)*rowG i:=by
        simp_rw [← Finset.sum_filter]
        rw [Finset.sum_eq_single i]
        · simp [rowG,Finset.mul_sum]
        · intro i' _ hi';simp [hi']
        · simp
      have s3 : ∑ i' : Fin a,∑ j' : Fin b,(if j'=j then (rG-sG)*vG i' j' else 0) =
          (rG-sG)*colG j:=by
        simp_rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ j),← Finset.mul_sum]
        rfl
      have s4 : ∑ i' : Fin a,∑ j' : Fin b,sG*vG i' j'=sG*TG:=by
        dsimp [TG];rw [Fintype.sum_prod_type];simp_rw [Finset.mul_sum]
      rw [s1,s2,s3,s4]
    have h2 : ∑ j' : Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inl (i,j)) (Sum.inr (Sum.inl j'))*vR j' =
        (uRG-vRG)*vR j+vRG*SR:=by
      have hs : ∀ j' : Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inl (i,j)) (Sum.inr (Sum.inl j'))*vR j' =
          (if j'=j then (uRG-vRG)*vR j' else 0)+vRG*vR j':=by
        intro j';simp only [q109]
        by_cases hj:j=j'
        · simp [hj];ring
        · simp [hj,Ne.symm hj]
      simp_rw [hs,Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ j),← Finset.mul_sum];try rfl
    have h3 : ∑ i' : Fin a,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inl (i,j)) (Sum.inr (Sum.inr i'))*vC i' =
        (uCG-vCG)*vC i+vCG*SC:=by
      have hs : ∀ i' : Fin a,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inl (i,j)) (Sum.inr (Sum.inr i'))*vC i' =
          (if i'=i then (uCG-vCG)*vC i' else 0)+vCG*vC i':=by
        intro i';simp only [q109]
        by_cases hi:i=i'
        · simp [hi];ring
        · simp [hi,Ne.symm hi]
      simp_rw [hs,Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ i),← Finset.mul_sum];try rfl
    change _+(_+_)=0 at h0
    rw [h1] at h0
    change (1-pG-rG+sG)*vG i j+(pG-sG)*rowG i+(rG-sG)*colG j+sG*TG +
      ((∑ j' : Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inl (i,j)) (Sum.inr (Sum.inl j'))*vR j') +
       (∑ i' : Fin a,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inl (i,j)) (Sum.inr (Sum.inr i'))*vC i'))=0 at h0
    rw [h2,h3] at h0
    linarith
  have hR_eq : ∀ j:Fin b,(uRG-vRG)*colG j+vRG*TG+(1-pR)*vR j+pR*SR+wRC*SC=0:=by
    intro j
    have h0:=congr_fun hv (Sum.inr (Sum.inl j))
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at h0
    have h1 : ∑ x:Fin a × Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inl j)) (Sum.inl x)*vG x.1 x.2 =
        (uRG-vRG)*colG j+vRG*TG:=by
      rw [Fintype.sum_prod_type_right]
      have hs : ∀ j' : Fin b,∑ i' : Fin a,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inl j)) (Sum.inl (i',j'))*vG i' j' =
          (if j'=j then (uRG-vRG)*colG j' else 0)+vRG*colG j':=by
        intro j';simp only [q109]
        by_cases hj:j=j'
        · subst hj;simp [colG,← Finset.mul_sum];ring
        · simp [hj,Ne.symm hj,colG,Finset.mul_sum]
      simp_rw [hs,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),← Finset.mul_sum,← hTG_col]
    have h2 : ∑ j' : Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j'))*vR j' =
        (1-pR)*vR j+pR*SR:=by
      have hs : ∀ j' : Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j'))*vR j' =
          (if j'=j then (1-pR)*vR j' else 0)+pR*vR j':=by
        intro j';simp only [q109]
        by_cases hj:j=j'
        · simp [hj];ring
        · simp [hj,Ne.symm hj]
      simp_rw [hs,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),← Finset.mul_sum];try rfl
    have h3 : ∑ i' : Fin a,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i'))*vC i' =
        wRC*SC:=by
      simp only [q109,← Finset.mul_sum];rfl
    change (∑ x:Fin a × Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inl j)) (Sum.inl x)*vG x.1 x.2) +
      ((∑ j' : Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j'))*vR j') +
       (∑ i' : Fin a,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i'))*vC i'))=0 at h0
    rw [h1,h2,h3] at h0
    linarith
  have hC_eq : ∀ i:Fin a,(uCG-vCG)*rowG i+vCG*TG+wRC*SR+(1-rC)*vC i+rC*SC=0:=by
    intro i
    have h0:=congr_fun hv (Sum.inr (Sum.inr i))
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.zero_apply] at h0
    have h1 : ∑ x:Fin a × Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inr i)) (Sum.inl x)*vG x.1 x.2 =
        (uCG-vCG)*rowG i+vCG*TG:=by
      rw [Fintype.sum_prod_type]
      have hs : ∀ i' : Fin a,∑ j' : Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inr i)) (Sum.inl (i',j'))*vG i' j' =
          (if i'=i then (uCG-vCG)*rowG i' else 0)+vCG*rowG i':=by
        intro i';simp only [q109]
        by_cases hi:i=i'
        · subst hi;simp [rowG,← Finset.mul_sum];ring
        · simp [hi,Ne.symm hi,rowG,Finset.mul_sum]
      simp_rw [hs,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),← Finset.mul_sum,← hTG_row]
    have h2 : ∑ j' : Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j'))*vR j' =
        wRC*SR:=by
      simp only [q109,← Finset.mul_sum];rfl
    have h3 : ∑ i' : Fin a,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i'))*vC i' =
        (1-rC)*vC i+rC*SC:=by
      have hs : ∀ i' : Fin a,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i'))*vC i' =
          (if i'=i then (1-rC)*vC i' else 0)+rC*vC i':=by
        intro i';simp only [q109]
        by_cases hi:i=i'
        · simp [hi];ring
        · simp [hi,Ne.symm hi]
      simp_rw [hs,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),← Finset.mul_sum];try rfl
    change (∑ x:Fin a × Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inr i)) (Sum.inl x)*vG x.1 x.2) +
      ((∑ j' : Fin b,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j'))*vR j') +
       (∑ i' : Fin a,q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i'))*vC i'))=0 at h0
    rw [h1,h2,h3] at h0
    linarith
  have ha1:((a-1:ℕ):ℝ)=(a:ℝ)-1:=by rw [Nat.cast_sub ha,Nat.cast_one]
  have hb1:((b-1:ℕ):ℝ)=(b:ℝ)-1:=by rw [Nat.cast_sub hb,Nat.cast_one]
  have hab1:(((a-1)*(b-1):ℕ):ℝ)=((a:ℝ)-1)*((b:ℝ)-1):=by push_cast [ha1,hb1];rfl
  let cR:=uRG+((b-1:ℕ):ℝ)*vRG
  let cC:=uCG+((a-1:ℕ):ℝ)*vCG
  let k00:=1+((b-1:ℕ):ℝ)*pG+((a-1:ℕ):ℝ)*rG+(((a-1)*(b-1):ℕ):ℝ)*sG
  let k01:=(a:ℝ)*cR
  let k02:=(b:ℝ)*cC
  let k10:=cR
  let k11:=1+((b-1:ℕ):ℝ)*pR
  let k12:=(b:ℝ)*wRC
  let k20:=cC
  let k21:=(a:ℝ)*wRC
  let k22:=1+((a-1:ℕ):ℝ)*rC
  have hSRdef0 : ∑ j:Fin b,vR j=SR:=rfl
  have hSCdef0 : ∑ i:Fin a,vC i=SC:=rfl
  have hTG_ij : ∑ i:Fin a,∑ j:Fin b,vG i j=TG:=by dsimp [TG];rw [Fintype.sum_prod_type]
  have hTGr0 : ∑ i:Fin a,rowG i=TG:=hTG_row.symm
  have hTGc0 : ∑ j:Fin b,colG j=TG:=hTG_col.symm
  have hrow_eq0 : ∀ i:Fin a,∑ j:Fin b,vG i j=rowG i:=fun _=>rfl
  have hsys0:k00*TG+k01*SR+k02*SC=0:=by
    have hsum:=Finset.sum_eq_zero fun i (_:i ∈ Finset.univ) =>
      Finset.sum_eq_zero fun j (_:j ∈ Finset.univ)=>hG_eq i j
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hrow_eq0,hTGr0,hTGc0,hSRdef0,hSCdef0] at hsum
    dsimp [k00,k01,k02,cR,cC];rw [ha1,hb1,hab1]
    linarith only [hsum]
  have hSRdef : ∑ j:Fin b,vR j=SR:=rfl
  have hSCdef : ∑ i:Fin a,vC i=SC:=rfl
  have hTGc : ∑ j:Fin b,colG j=TG:=hTG_col.symm
  have hTGr : ∑ i:Fin a,rowG i=TG:=hTG_row.symm
  have hsys1:k10*TG+k11*SR+k12*SC=0:=by
    have hsum:=Finset.sum_eq_zero fun j (_:j ∈ Finset.univ)=>hR_eq j
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsum
    rw [hTGc,hSRdef] at hsum
    dsimp [k10,k11,k12,cR];rw [hb1]
    linarith only [hsum]
  have hsys2:k20*TG+k21*SR+k22*SC=0:=by
    have hsum:=Finset.sum_eq_zero fun i (_:i ∈ Finset.univ)=>hC_eq i
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsum
    rw [hTGr,hSCdef] at hsum
    dsimp [k20,k21,k22,cC];rw [ha1]
    linarith only [hsum]
  have h3x3_zero:TG=0∧SR=0∧SC=0:=by
    let M:Matrix (Fin 3) (Fin 3) ℝ:=!![k00,k01,k02;k10,k11,k12;k20,k21,k22]
    let w3:Fin 3→ℝ:=![TG,SR,SC]
    have hMw:M.mulVec w3=0:=by
      ext idx;fin_cases idx <;> simp [M,w3,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
      · exact hsys0
      · exact hsys1
      · exact hsys2
    have hdetM:M.det ≠ 0:=by
      have hdetM_eq:M.det=k00*(k11*k22-k12*k21)-k01*(k10*k22-k12*k20)+k02*(k10*k21-k11*k20):=by
        simp [M,Matrix.det_fin_three];ring
      rw [hdetM_eq];exact hdetK0
    have hMw' : (M.adjugate*M).mulVec w3=0:=by
      rw [← Matrix.mulVec_mulVec,hMw,Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at hMw'
    have hw3:w3=0:=funext fun i=>(mul_eq_zero.mp (congr_fun hMw' i)).resolve_left hdetM
    exact ⟨congr_fun hw3 0,congr_fun hw3 1,congr_fun hw3 2⟩
  rcases h3x3_zero with ⟨hTG0,hSR0,hSC0⟩
  have hrowC0 : ∀ i:Fin a,rowG i=0∧vC i=0:=by
    intro i
    have hsum_j:=Finset.sum_eq_zero fun j (_:j ∈ Finset.univ)=>hG_eq i j
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsum_j
    have hrowj : ∑ j:Fin b,vG i j=rowG i:=rfl
    rw [hrowj,hTGc,hSRdef,hTG0,hSR0,hSC0] at hsum_j
    have he1:(1+((b-1:ℕ):ℝ)*pG-rG-((b-1:ℕ):ℝ)*sG)*rowG i +
        ((b:ℝ)*(uCG-vCG))*vC i=0:=by
      rw [hb1];linarith only [hsum_j]
    have he2:(uCG-vCG)*rowG i+(1-rC)*vC i=0:=by
      have hc:=hC_eq i
      rw [hTG0,hSR0,hSC0] at hc
      linarith [hc]
    let dA:=(1+((b-1:ℕ):ℝ)*pG-rG-((b-1:ℕ):ℝ)*sG)*(1-rC) -
      ((b:ℝ)*(uCG-vCG))*(uCG-vCG)
    have hrG0:dA*rowG i=0:=by dsimp [dA];linear_combination (1-rC)*he1-((b:ℝ)*(uCG-vCG))*he2
    have hvC0:dA*vC i=0:=by
      dsimp [dA];linear_combination -(uCG-vCG)*he1+(1+((b-1:ℕ):ℝ)*pG-rG-((b-1:ℕ):ℝ)*sG)*he2
    exact ⟨(mul_eq_zero.mp hrG0).resolve_left hdetKa,(mul_eq_zero.mp hvC0).resolve_left hdetKa⟩
  have hcolR0 : ∀ j:Fin b,colG j=0∧vR j=0:=by
    intro j
    have hsum_i:=Finset.sum_eq_zero fun i (_:i ∈ Finset.univ)=>hG_eq i j
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hsum_i
    have he1:(1-pG+((a-1:ℕ):ℝ)*rG-((a-1:ℕ):ℝ)*sG)*colG j +
        ((a:ℝ)*(uRG-vRG))*vR j=0:=by
      have hcolj : ∑ i:Fin a,vG i j=colG j:=rfl
      rw [hcolj,hTGr,hSCdef,hTG0,hSR0,hSC0] at hsum_i
      rw [ha1];linarith only [hsum_i]
    have he2:(uRG-vRG)*colG j+(1-pR)*vR j=0:=by
      have hr:=hR_eq j
      rw [hTG0,hSR0,hSC0] at hr
      linarith [hr]
    let dB:=(1-pG+((a-1:ℕ):ℝ)*rG-((a-1:ℕ):ℝ)*sG)*(1-pR) -
      ((a:ℝ)*(uRG-vRG))*(uRG-vRG)
    have hcG0:dB*colG j=0:=by dsimp [dB];linear_combination (1-pR)*he1-((a:ℝ)*(uRG-vRG))*he2
    have hvR0:dB*vR j=0:=by
      dsimp [dB];linear_combination -(uRG-vRG)*he1+(1-pG+((a-1:ℕ):ℝ)*rG-((a-1:ℕ):ℝ)*sG)*he2
    exact ⟨(mul_eq_zero.mp hcG0).resolve_left hdetKb,(mul_eq_zero.mp hvR0).resolve_left hdetKb⟩
  have hvG0 : ∀ i j,vG i j=0:=by
    intro i j
    have hg:=hG_eq i j
    rw [(hrowC0 i).1,(hrowC0 i).2,(hcolR0 j).1,(hcolR0 j).2,hTG0,hSR0,hSC0] at hg
    have hmul:(1-pG-rG+sG)*vG i j=0:=by linarith [hg]
    exact (mul_eq_zero.mp hmul).resolve_left hkD
  ext x
  rcases x with ⟨i,j⟩ | j | i
  · exact hvG0 i j
  · exact (hcolR0 j).2
  · exact (hrowC0 i).2
def q115 (a b:ℕ)
    (pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk:ℝ):Prop :=
      let N:ℝ:=(a*b+b+a:ℕ)
      let cG:=1+((b-1:ℕ):ℝ)*pG+((a-1:ℕ):ℝ)*rG+(((a-1)*(b-1):ℕ):ℝ)*sG
      let cR:=uRG+((b-1:ℕ):ℝ)*vRG
      let cC:=uCG+((a-1:ℕ):ℝ)*vCG
      let KdG:=cG*dG+cR*dR+cC*dC
      let KdR:=(a:ℝ)*cR*dG+(1+((b-1:ℕ):ℝ)*pR)*dR+(a:ℝ)*wRC*dC
      let KdC:=(b:ℝ)*cC*dG+(b:ℝ)*wRC*dR+(1+((a-1:ℕ):ℝ)*rC)*dC
      let KsG:=cG*sGk+cR*sRk+cC*sCk
      let KsR:=(a:ℝ)*cR*sGk+(1+((b-1:ℕ):ℝ)*pR)*sRk+(a:ℝ)*wRC*sCk
      let KsC:=(b:ℝ)*cC*sGk+(b:ℝ)*wRC*sRk+(1+((a-1:ℕ):ℝ)*rC)*sCk
      let Rsum:=uRG ^ 2+((b-1:ℕ):ℝ)*vRG ^ 2
      let Csum:=uCG ^ 2+((a-1:ℕ):ℝ)*vCG ^ 2
      let uvR:=2*uRG*vRG+((b-2:ℕ):ℝ)*vRG ^ 2
      let uvC:=2*uCG*vCG+((a-2:ℕ):ℝ)*vCG ^ 2
      let s_GG0:=dG ^ 2*(1+((b-1:ℕ):ℝ)*pG ^ 2+((a-1:ℕ):ℝ)*rG ^ 2 +
          (((a-1)*(b-1):ℕ):ℝ)*sG ^ 2)+dR ^ 2*Rsum+dC ^ 2*Csum
      let s_GGp:=dG ^ 2*(2*pG+((b-2:ℕ):ℝ)*pG ^ 2 +
          ((a-1:ℕ):ℝ)*(2*rG*sG+((b-2:ℕ):ℝ)*sG ^ 2))+dR ^ 2*uvR+dC ^ 2*Csum
      let s_GGr:=dG ^ 2*(2*rG+((a-2:ℕ):ℝ)*rG ^ 2 +
          ((b-1:ℕ):ℝ)*(2*pG*sG+((a-2:ℕ):ℝ)*sG ^ 2))+dR ^ 2*Rsum+dC ^ 2*uvC
      let s_GGs:=dG ^ 2*(2*sG+2*pG*rG+(2*(b-2):ℕ)*(pG*sG) +
          (2*(a-2):ℕ)*(rG*sG)+(((a-2)*(b-2):ℕ):ℝ)*sG ^ 2)+dR ^ 2*uvR+dC ^ 2*uvC
      let s_RR0:=dG ^ 2*(a:ℝ)*Rsum+dR ^ 2*(1+((b-1:ℕ):ℝ)*pR ^ 2)+dC ^ 2*(a:ℝ)*wRC ^ 2
      let s_RRp:=dG ^ 2*(a:ℝ)*uvR+dR ^ 2*(2*pR+((b-2:ℕ):ℝ)*pR ^ 2)+dC ^ 2*(a:ℝ)*wRC ^ 2
      let s_CC0:=dG ^ 2*(b:ℝ)*Csum+dR ^ 2*(b:ℝ)*wRC ^ 2+dC ^ 2*(1+((a-1:ℕ):ℝ)*rC ^ 2)
      let s_CCr:=dG ^ 2*(b:ℝ)*uvC+dR ^ 2*(b:ℝ)*wRC ^ 2+dC ^ 2*(2*rC+((a-2:ℕ):ℝ)*rC ^ 2)
      let s_RGu:=dG ^ 2*(uRG+((b-1:ℕ):ℝ)*vRG*pG+((a-1:ℕ):ℝ)*uRG*rG +
          (((a-1)*(b-1):ℕ):ℝ)*vRG*sG)+dR ^ 2*(uRG+((b-1:ℕ):ℝ)*pR*vRG)+dC ^ 2*wRC*cC
      let s_RGv:=dG ^ 2*(vRG+uRG*pG+((b-2:ℕ):ℝ)*vRG*pG+((a-1:ℕ):ℝ)*vRG*rG +
          ((a-1:ℕ):ℝ)*(uRG*sG+((b-2:ℕ):ℝ)*vRG*sG)) +
          dR ^ 2*(vRG+pR*uRG+((b-2:ℕ):ℝ)*pR*vRG)+dC ^ 2*wRC*cC
      let s_CGu:=dG ^ 2*(uCG+((a-1:ℕ):ℝ)*vCG*rG+((b-1:ℕ):ℝ)*uCG*pG +
          (((a-1)*(b-1):ℕ):ℝ)*vCG*sG)+dR ^ 2*wRC*cR+dC ^ 2*(uCG+((a-1:ℕ):ℝ)*rC*vCG)
      let s_CGv:=dG ^ 2*(vCG+uCG*rG+((a-2:ℕ):ℝ)*vCG*rG+((b-1:ℕ):ℝ)*vCG*pG +
          ((b-1:ℕ):ℝ)*(uCG*sG+((a-2:ℕ):ℝ)*vCG*sG)) +
          dR ^ 2*wRC*cR+dC ^ 2*(vCG+rC*uCG+((a-2:ℕ):ℝ)*rC*vCG)
      let s_RC:=dG ^ 2*cR*cC+dR ^ 2*wRC*(1+((b-1:ℕ):ℝ)*pR) +
          dC ^ 2*wRC*(1+((a-1:ℕ):ℝ)*rC)
      N*(2-8*s_GG0)+8*KdG*KdG=0 ∧
      N*((3*pG-pG ^ 3)-8*s_GGp)+8*KdG*KdG=0 ∧
      N*((3*rG-rG ^ 3)-8*s_GGr)+8*KdG*KdG=0 ∧
      N*((3*sG-sG ^ 3)-8*s_GGs)+8*KdG*KdG=0 ∧
      N*(2-8*s_RR0)+8*KdR*KdR=0 ∧
      N*((3*pR-pR ^ 3)-8*s_RRp)+8*KdR*KdR=0 ∧
      N*(2-8*s_CC0)+8*KdC*KdC=0 ∧
      N*((3*rC-rC ^ 3)-8*s_CCr)+8*KdC*KdC=0 ∧
      N*((3*uRG-uRG ^ 3)-8*s_RGu)+8*KdR*KdG=0 ∧
      N*((3*vRG-vRG ^ 3)-8*s_RGv)+8*KdR*KdG=0 ∧
      N*((3*uCG-uCG ^ 3)-8*s_CGu)+8*KdC*KdG=0 ∧
      N*((3*vCG-vCG ^ 3)-8*s_CGv)+8*KdC*KdG=0 ∧
      N*((3*wRC-wRC ^ 3)-8*s_RC)+8*KdR*KdC=0 ∧
      dG*KsG-1=0∧dR*KsR-1=0∧dC*KsC-1=0
lemma q116 (a b:ℕ) (ha:4 ≤ a) (hb:4 ≤ b)
    (pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk:ℝ)
    (heqs:q115 a b pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk)
    (i1:Fin a) (j1:Fin b) (y:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a) :
    let N:ℕ:=a*b+b+a
    let K:=q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC
    let cG:=1+((b-1:ℕ):ℝ)*pG+((a-1:ℕ):ℝ)*rG+(((a-1)*(b-1):ℕ):ℝ)*sG
    let cR:=uRG+((b-1:ℕ):ℝ)*vRG
    let cC:=uCG+((a-1:ℕ):ℝ)*vCG
    let KdG:=cG*dG+cR*dR+cC*dC
    let KdR:=(a:ℝ)*cR*dG+(1+((b-1:ℕ):ℝ)*pR)*dR+(a:ℝ)*wRC*dC
    let KdC:=(b:ℝ)*cC*dG+(b:ℝ)*wRC*dR+(1+((a-1:ℕ):ℝ)*rC)*dC
    (3*K (Sum.inl (i1,j1)) y-K (Sum.inl (i1,j1)) y ^ 3)/2 =
      4*((dG ^ 2*(∑ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) y) +
            dR ^ 2*(∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) y) +
            dC ^ 2*(∑ i:Fin a,K (Sum.inl (i1,j1)) (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) y)) -
           KdG*(match y with | Sum.inl _=>KdG | Sum.inr (Sum.inl _)=>KdR | Sum.inr (Sum.inr _)=>KdC)/(N:ℝ)):=by
  intro N K cG cR cC KdG KdR KdC
  have hN_pos:0 < N:=by dsimp [N];omega
  have hNR:(0:ℝ) < (N:ℝ):=Nat.cast_pos.mpr hN_pos
  have ha1:((a-1:ℕ):ℝ)=(a:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ a),Nat.cast_one]
  have hb1:((b-1:ℕ):ℝ)=(b:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ b),Nat.cast_one]
  have ha2:((a-2:ℕ):ℝ)=(a:ℝ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ a),Nat.cast_two]
  have hb2:((b-2:ℕ):ℝ)=(b:ℝ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ b),Nat.cast_two]
  have hab1:(((a-1)*(b-1):ℕ):ℝ)=((a:ℝ)-1)*((b:ℝ)-1):=by push_cast [ha1,hb1];rfl
  have hab2:(((a-2)*(b-2):ℕ):ℝ)=((a:ℝ)-2)*((b:ℝ)-2):=by push_cast [ha2,hb2];rfl
  have q165 : ∀ val lhs Kd1 Kd2 Kd1' Kd2' sxy sxy' : ℝ,
      ((N:ℝ)*(val-8*sxy')+8*Kd1'*Kd2'=0) →
      lhs=val/2→Kd1*Kd2=Kd1'*Kd2'→sxy=sxy'→lhs=4*(sxy-Kd1*Kd2/(N:ℝ)):=by
    intro val lhs Kd1 Kd2 Kd1' Kd2' sxy sxy' heq hl hkd hs
    rw [hl,hkd,hs]
    have hdiv:=congrArg (fun z=>z/(2*(N:ℝ))) heq
    simp only [zero_div] at hdiv
    field_simp [hNR.ne'] at hdiv ⊢
    linarith only [hdiv]
  rcases heqs with ⟨he0,he1,he2,he3,_,_,_,_,he8,he9,he10,he11,_,_,_,_⟩
  rcases y with ⟨i2,j2⟩ | j2 | i2 <;> dsimp only
  ·
    have q167 : ∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) (Sum.inl (i2,j2)) =
        if j1=j2 then uRG ^ 2+((b-1:ℕ):ℝ)*vRG ^ 2 else 2*uRG*vRG+((b-2:ℕ):ℝ)*vRG ^ 2:=by
      simp only [K,q109]
      by_cases hj:j1=j2
      · subst hj
        have hs : ∀ j:Fin b,(if j1=j then uRG else vRG)*(if j=j1 then uRG else vRG) =
            if j=j1 then uRG ^ 2 else vRG ^ 2:=by
          intro j;
          by_cases h:j=j1
          · subst h;simp;try ring
          · simp [h,Ne.symm h];try ring
        simp_rw [hs];rw [q49 (by omega:1 ≤ b) j1 (uRG ^ 2) (vRG ^ 2)];simp [hb1]
      · have hs : ∀ j:Fin b,(if j1=j then uRG else vRG)*(if j=j2 then uRG else vRG) =
            if j=j1 then uRG*vRG else if j=j2 then vRG*uRG else vRG ^ 2:=by
          intro j;by_cases h1:j=j1 <;> by_cases h2:j=j2
          · subst h1 h2;exact absurd rfl hj
          · subst h1;simp [h2,Ne.symm h2];try ring
          · subst h2;simp [h1,Ne.symm h1];try ring
          · simp [h1,Ne.symm h1,h2,Ne.symm h2];try ring
        simp_rw [hs];rw [q50 (by omega:2 ≤ b) hj (uRG*vRG) (vRG*uRG) (vRG ^ 2)]
        simp [hj,hb2];ring
    have q168 : ∑ i:Fin a,K (Sum.inl (i1,j1)) (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) (Sum.inl (i2,j2)) =
        if i1=i2 then uCG ^ 2+((a-1:ℕ):ℝ)*vCG ^ 2 else 2*uCG*vCG+((a-2:ℕ):ℝ)*vCG ^ 2:=by
      simp only [K,q109]
      by_cases hi:i1=i2
      · subst hi
        have hs : ∀ i:Fin a,(if i1=i then uCG else vCG)*(if i=i1 then uCG else vCG) =
            if i=i1 then uCG ^ 2 else vCG ^ 2:=by
          intro i;
          by_cases h:i=i1
          · subst h;simp;try ring
          · simp [h,Ne.symm h];try ring
        simp_rw [hs];rw [q49 (by omega:1 ≤ a) i1 (uCG ^ 2) (vCG ^ 2)];simp [ha1]
      · have hs : ∀ i:Fin a,(if i1=i then uCG else vCG)*(if i=i2 then uCG else vCG) =
            if i=i1 then uCG*vCG else if i=i2 then vCG*uCG else vCG ^ 2:=by
          intro i;by_cases h1:i=i1 <;> by_cases h2:i=i2
          · subst h1 h2;exact absurd rfl hi
          · subst h1;simp [h2,Ne.symm h2];try ring
          · subst h2;simp [h1,Ne.symm h1];try ring
          · simp [h1,Ne.symm h1,h2,Ne.symm h2];try ring
        simp_rw [hs];rw [q50 (by omega:2 ≤ a) hi (uCG*vCG) (vCG*uCG) (vCG ^ 2)]
        simp [hi,ha2];ring
    by_cases hi:i1=i2 <;> by_cases hj:j1=j2
    · subst hi hj
      have q166 : ∑ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inl (i1,j1)) =
          1+((b-1:ℕ):ℝ)*pG ^ 2+((a-1:ℕ):ℝ)*rG ^ 2+(((a-1)*(b-1):ℕ):ℝ)*sG ^ 2:=by
        have hs : ∀ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inl (i1,j1)) =
            if i=i1 then 1+((b-1:ℕ):ℝ)*pG ^ 2 else rG ^ 2+((b-1:ℕ):ℝ)*sG ^ 2:=by
          intro i;simp only [K,q109]
          by_cases h:i=i1
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i1 then if j=j1 then 1 else pG else if j=j1 then rG else sG) =
                if j=j1 then 1*1 else pG*pG:=by
              intro j;by_cases hj:j=j1
              · subst h hj;simp
              · subst h;simp [hj,Ne.symm hj]
            simp_rw [hsj];rw [q49 (by omega:1 ≤ b) j1 (1*1) (pG*pG),if_pos h,hb1];ring
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i1 then if j=j1 then 1 else pG else if j=j1 then rG else sG) =
                if j=j1 then rG*rG else sG*sG:=by
              intro j;by_cases hj:j=j1
              · subst hj;simp [h,Ne.symm h]
              · simp [h,Ne.symm h,hj,Ne.symm hj]
            simp_rw [hsj];rw [q49 (by omega:1 ≤ b) j1 (rG*rG) (sG*sG),if_neg h,hb1];ring
        simp_rw [hs];rw [q49 (by omega:1 ≤ a) i1 (1+((b-1:ℕ):ℝ)*pG ^ 2) (rG ^ 2+((b-1:ℕ):ℝ)*sG ^ 2)]
        rw [ha1,hb1,hab1];ring
      rw [q166,q167,q168];simp only [ite_true,ite_false]
      simp only [K,q109,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he0 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
    · subst hi
      have q166 : ∑ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inl (i1,j2)) =
          2*pG+((b-2:ℕ):ℝ)*pG ^ 2+((a-1:ℕ):ℝ)*(2*rG*sG+((b-2:ℕ):ℝ)*sG ^ 2):=by
        have hs : ∀ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inl (i1,j2)) =
            if i=i1 then 2*pG+((b-2:ℕ):ℝ)*pG ^ 2 else 2*rG*sG+((b-2:ℕ):ℝ)*sG ^ 2:=by
          intro i;simp only [K,q109]
          by_cases h:i=i1
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i1 then if j=j2 then 1 else pG else if j=j2 then rG else sG) =
                if j=j1 then pG else if j=j2 then pG else pG ^ 2:=by
              intro j;by_cases hj1:j=j1 <;> by_cases hj2:j=j2
              · subst hj1 hj2;exact absurd rfl hj
              · subst hj1;simp [h,hj2,Ne.symm hj2];try ring
              · subst hj2;simp [h,hj1,Ne.symm hj1];try ring
              · simp [h,hj1,Ne.symm hj1,hj2,Ne.symm hj2];try ring
            simp_rw [hsj];rw [q50 (by omega:2 ≤ b) hj pG pG (pG ^ 2),if_pos h,hb2];ring
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i1 then if j=j2 then 1 else pG else if j=j2 then rG else sG) =
                if j=j1 then rG*sG else if j=j2 then sG*rG else sG ^ 2:=by
              intro j;by_cases hj1:j=j1 <;> by_cases hj2:j=j2
              · subst hj1 hj2;exact absurd rfl hj
              · subst hj1;simp [h,Ne.symm h,hj2,Ne.symm hj2];try ring
              · subst hj2;simp [h,Ne.symm h,hj1,Ne.symm hj1];try ring
              · simp [h,Ne.symm h,hj1,Ne.symm hj1,hj2,Ne.symm hj2];try ring
            simp_rw [hsj];rw [q50 (by omega:2 ≤ b) hj (rG*sG) (sG*rG) (sG ^ 2),if_neg h,hb2];ring
        simp_rw [hs]
        rw [q49 (by omega:1 ≤ a) i1 (2*pG+((b-2:ℕ):ℝ)*pG ^ 2) (2*rG*sG+((b-2:ℕ):ℝ)*sG ^ 2)]
        try rw [ha1,hb2];try ring
      rw [q166,q167,q168,if_neg hj];simp only [ite_true,ite_false]
      simp only [K,q109,if_neg hj,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he1 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
    · subst hj
      have q166 : ∑ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inl (i2,j1)) =
          2*rG+((a-2:ℕ):ℝ)*rG ^ 2+((b-1:ℕ):ℝ)*(2*pG*sG+((a-2:ℕ):ℝ)*sG ^ 2):=by
        rw [Finset.sum_comm]
        have hs : ∀ j:Fin b,∑ i:Fin a,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inl (i2,j1)) =
            if j=j1 then 2*rG+((a-2:ℕ):ℝ)*rG ^ 2 else 2*pG*sG+((a-2:ℕ):ℝ)*sG ^ 2:=by
          intro j;simp only [K,q109]
          by_cases h:j=j1
          · have hsi : ∀ i:Fin a,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i2 then if j=j1 then 1 else pG else if j=j1 then rG else sG) =
                if i=i1 then rG else if i=i2 then rG else rG ^ 2:=by
              intro i;by_cases hi1:i=i1 <;> by_cases hi2:i=i2
              · subst hi1 hi2;exact absurd rfl hi
              · subst hi1;simp [h,hi2,Ne.symm hi2];try ring
              · subst hi2;simp [h,hi1,Ne.symm hi1];try ring
              · simp [h,hi1,Ne.symm hi1,hi2,Ne.symm hi2];try ring
            simp_rw [hsi];rw [q50 (by omega:2 ≤ a) hi rG rG (rG ^ 2),if_pos h,ha2];ring
          · have hsi : ∀ i:Fin a,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i2 then if j=j1 then 1 else pG else if j=j1 then rG else sG) =
                if i=i1 then pG*sG else if i=i2 then sG*pG else sG ^ 2:=by
              intro i;by_cases hi1:i=i1 <;> by_cases hi2:i=i2
              · subst hi1 hi2;exact absurd rfl hi
              · subst hi1;simp [h,Ne.symm h,hi2,Ne.symm hi2];try ring
              · subst hi2;simp [h,Ne.symm h,hi1,Ne.symm hi1];try ring
              · simp [h,Ne.symm h,hi1,Ne.symm hi1,hi2,Ne.symm hi2];try ring
            simp_rw [hsi];rw [q50 (by omega:2 ≤ a) hi (pG*sG) (sG*pG) (sG ^ 2),if_neg h,ha2];ring
        simp_rw [hs]
        rw [q49 (by omega:1 ≤ b) j1 (2*rG+((a-2:ℕ):ℝ)*rG ^ 2) (2*pG*sG+((a-2:ℕ):ℝ)*sG ^ 2)]
        try rw [hb1,ha2];try ring
      rw [q166,q167,q168,if_neg hi];simp only [ite_true,ite_false]
      simp only [K,q109,if_neg hi,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he2 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
    · have q166 : ∑ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inl (i2,j2)) =
          2*sG+2*pG*rG+(2*(b-2):ℕ)*(pG*sG) +
          (2*(a-2):ℕ)*(rG*sG)+(((a-2)*(b-2):ℕ):ℝ)*sG ^ 2:=by
        have hs : ∀ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inl (i2,j2)) =
            if i=i1 then sG+pG*rG+((b-2:ℕ):ℝ)*(pG*sG)
            else if i=i2 then rG*pG+sG+((b-2:ℕ):ℝ)*(sG*pG)
            else 2*rG*sG+((b-2:ℕ):ℝ)*sG ^ 2:=by
          intro i;simp only [K,q109]
          by_cases hi1:i=i1 <;> by_cases hi2:i=i2
          · subst hi1 hi2;exact absurd rfl hi
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i2 then if j=j2 then 1 else pG else if j=j2 then rG else sG) =
                if j=j1 then sG else if j=j2 then pG*rG else pG*sG:=by
              intro j;by_cases hj1:j=j1 <;> by_cases hj2:j=j2
              · subst hj1 hj2;exact absurd rfl hj
              · subst hj1;simp [hi1,hi2,hi,hj,hj2,Ne.symm hj2]
              · subst hj2;simp [hi1,hi2,hi,hj,hj1,Ne.symm hj1]
              · simp [hi1,hi2,hi,hj,hj1,Ne.symm hj1,hj2,Ne.symm hj2]
            simp_rw [hsj];rw [q50 (by omega:2 ≤ b) hj sG (pG*rG) (pG*sG),if_pos hi1];try ring
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i2 then if j=j2 then 1 else pG else if j=j2 then rG else sG) =
                if j=j1 then rG*pG else if j=j2 then sG else sG*pG:=by
              intro j;by_cases hj1:j=j1 <;> by_cases hj2:j=j2
              · subst hj1 hj2;exact absurd rfl hj
              · subst hj1;simp [hi1,Ne.symm hi1,hi2,hi,Ne.symm hi,hj,hj2,Ne.symm hj2]
              · subst hj2;simp [hi1,Ne.symm hi1,hi2,hi,Ne.symm hi,hj,hj1,Ne.symm hj1]
              · simp [hi1,Ne.symm hi1,hi2,hi,Ne.symm hi,hj,hj1,Ne.symm hj1,hj2,Ne.symm hj2]
            simp_rw [hsj];rw [q50 (by omega:2 ≤ b) hj (rG*pG) sG (sG*pG),if_neg hi1,if_pos hi2];try ring
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i2 then if j=j2 then 1 else pG else if j=j2 then rG else sG) =
                if j=j1 then rG*sG else if j=j2 then sG*rG else sG ^ 2:=by
              intro j;by_cases hj1:j=j1 <;> by_cases hj2:j=j2
              · subst hj1 hj2;exact absurd rfl hj
              · subst hj1;simp [hi1,Ne.symm hi1,hi2,hi,Ne.symm hi,hj,hj2,Ne.symm hj2];try ring
              · subst hj2;simp [hi1,Ne.symm hi1,hi2,hi,Ne.symm hi,hj,hj1,Ne.symm hj1];try ring
              · simp [hi1,Ne.symm hi1,hi2,hi,Ne.symm hi,hj,hj1,Ne.symm hj1,hj2,Ne.symm hj2];try ring
            simp_rw [hsj];rw [q50 (by omega:2 ≤ b) hj (rG*sG) (sG*rG) (sG ^ 2),if_neg hi1,if_neg hi2];ring
        simp_rw [hs]
        rw [q50 (by omega:2 ≤ a) hi (sG+pG*rG+((b-2:ℕ):ℝ)*(pG*sG))
          (rG*pG+sG+((b-2:ℕ):ℝ)*(sG*pG)) (2*rG*sG+((b-2:ℕ):ℝ)*sG ^ 2)]
        push_cast [ha2,hb2,hab2];ring
      rw [q166,q167,q168,if_neg hj,if_neg hi]
      simp only [K,q109,if_neg hi,if_neg hj,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he3 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
  ·
    have q166 : ∑ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inl j2)) =
        if j1=j2 then uRG+((b-1:ℕ):ℝ)*vRG*pG+((a-1:ℕ):ℝ)*uRG*rG +
          (((a-1)*(b-1):ℕ):ℝ)*vRG*sG
        else vRG+uRG*pG+((b-2:ℕ):ℝ)*vRG*pG+((a-1:ℕ):ℝ)*vRG*rG +
          ((a-1:ℕ):ℝ)*(uRG*sG+((b-2:ℕ):ℝ)*vRG*sG):=by
      by_cases hj:j1=j2
      · subst hj
        have hs : ∀ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inl j1)) =
            if i=i1 then uRG+((b-1:ℕ):ℝ)*(pG*vRG) else rG*uRG+((b-1:ℕ):ℝ)*(sG*vRG):=by
          intro i;simp only [K,q109]
          by_cases hi:i=i1
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if j=j1 then uRG else vRG)=if j=j1 then uRG else pG*vRG:=by
              intro j;
              by_cases h:j=j1
              · subst h;simp [hi]
              · simp [hi,h,Ne.symm h]
            simp_rw [hsj];rw [q49 (by omega:1 ≤ b) j1 uRG (pG*vRG),if_pos hi]
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if j=j1 then uRG else vRG)=if j=j1 then rG*uRG else sG*vRG:=by
              intro j;
              by_cases h:j=j1
              · subst h;simp [hi,Ne.symm hi]
              · simp [hi,Ne.symm hi,h,Ne.symm h]
            simp_rw [hsj];rw [q49 (by omega:1 ≤ b) j1 (rG*uRG) (sG*vRG),if_neg hi]
        simp_rw [hs];rw [q49 (by omega:1 ≤ a) i1 (uRG+((b-1:ℕ):ℝ)*(pG*vRG))
          (rG*uRG+((b-1:ℕ):ℝ)*(sG*vRG)),ite_true]
        rw [ha1,hb1,hab1];ring
      · have hs : ∀ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inl j2)) =
            if i=i1 then vRG+pG*uRG+((b-2:ℕ):ℝ)*(pG*vRG)
            else rG*vRG+sG*uRG+((b-2:ℕ):ℝ)*(sG*vRG):=by
          intro i;simp only [K,q109]
          by_cases hi:i=i1
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if j=j2 then uRG else vRG)=if j=j1 then vRG else if j=j2 then pG*uRG else pG*vRG:=by
              intro j;by_cases hj1:j=j1 <;> by_cases hj2:j=j2
              · subst hj1 hj2;exact absurd rfl hj
              · subst hj1;simp [hi,hj2,Ne.symm hj2]
              · subst hj2;simp [hi,hj1,Ne.symm hj1]
              · simp [hi,hj1,Ne.symm hj1,hj2,Ne.symm hj2]
            simp_rw [hsj];rw [q50 (by omega:2 ≤ b) hj vRG (pG*uRG) (pG*vRG),if_pos hi]
          · have hsj : ∀ j:Fin b,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if j=j2 then uRG else vRG)=if j=j1 then rG*vRG else if j=j2 then sG*uRG else sG*vRG:=by
              intro j;by_cases hj1:j=j1 <;> by_cases hj2:j=j2
              · subst hj1 hj2;exact absurd rfl hj
              · subst hj1;simp [hi,Ne.symm hi,hj2,Ne.symm hj2]
              · subst hj2;simp [hi,Ne.symm hi,hj1,Ne.symm hj1]
              · simp [hi,Ne.symm hi,hj1,Ne.symm hj1,hj2,Ne.symm hj2]
            simp_rw [hsj];rw [q50 (by omega:2 ≤ b) hj (rG*vRG) (sG*uRG) (sG*vRG),if_neg hi]
        simp_rw [hs];rw [q49 (by omega:1 ≤ a) i1 (vRG+pG*uRG+((b-2:ℕ):ℝ)*(pG*vRG))
          (rG*vRG+sG*uRG+((b-2:ℕ):ℝ)*(sG*vRG)),if_neg hj]
        try rw [ha1,hb2];try ring
    have q167 : ∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j2)) =
        if j1=j2 then uRG+((b-1:ℕ):ℝ)*pR*vRG else vRG+pR*uRG+((b-2:ℕ):ℝ)*pR*vRG:=by
      simp only [K,q109]
      by_cases hj:j1=j2
      · subst hj
        have hs : ∀ j:Fin b,(if j1=j then uRG else vRG)*(if j=j1 then 1 else pR) =
            if j=j1 then uRG else vRG*pR:=by
          intro j;
          by_cases h:j=j1
          · subst h;simp
          · simp [h,Ne.symm h]
        simp_rw [hs];rw [q49 (by omega:1 ≤ b) j1 uRG (vRG*pR)];try simp only [ite_true,ite_false];ring
      · have hs : ∀ j:Fin b,(if j1=j then uRG else vRG)*(if j=j2 then 1 else pR) =
            if j=j1 then uRG*pR else if j=j2 then vRG else vRG*pR:=by
          intro j;by_cases h1:j=j1 <;> by_cases h2:j=j2
          · subst h1 h2;exact absurd rfl hj
          · subst h1;simp [h2,Ne.symm h2]
          · subst h2;simp [h1,Ne.symm h1]
          · simp [h1,Ne.symm h1,h2,Ne.symm h2]
        simp_rw [hs];rw [q50 (by omega:2 ≤ b) hj (uRG*pR) vRG (vRG*pR),if_neg hj];ring
    have q168 : ∑ i:Fin a,K (Sum.inl (i1,j1)) (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j2)) =
        wRC*cC:=by
      simp only [K,q109]
      have hs : ∀ i:Fin a,(if i1=i then uCG else vCG)*wRC=if i=i1 then uCG*wRC else vCG*wRC:=by
        intro i;
        by_cases h:i=i1
        · subst h;simp
        · simp [h,Ne.symm h]
      simp_rw [hs];rw [q49 (by omega:1 ≤ a) i1 (uCG*wRC) (vCG*wRC)];dsimp [cC];ring
    rw [q166,q167,q168]
    by_cases hj:j1=j2
    · rw [if_pos hj,if_pos hj];simp only [K,q109,if_pos hj,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he8 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
    · rw [if_neg hj,if_neg hj];simp only [K,q109,if_neg hj,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he9 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
  ·
    have q166 : ∑ i:Fin a,∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inr i2)) =
        if i1=i2 then uCG+((a-1:ℕ):ℝ)*vCG*rG+((b-1:ℕ):ℝ)*uCG*pG +
          (((a-1)*(b-1):ℕ):ℝ)*vCG*sG
        else vCG+uCG*rG+((a-2:ℕ):ℝ)*vCG*rG+((b-1:ℕ):ℝ)*vCG*pG +
          ((b-1:ℕ):ℝ)*(uCG*sG+((a-2:ℕ):ℝ)*vCG*sG):=by
      rw [Finset.sum_comm]
      by_cases hi:i1=i2
      · subst hi
        have hs : ∀ j:Fin b,∑ i:Fin a,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inr i1)) =
            if j=j1 then uCG+((a-1:ℕ):ℝ)*(rG*vCG) else pG*uCG+((a-1:ℕ):ℝ)*(sG*vCG):=by
          intro j;simp only [K,q109]
          by_cases hj:j=j1
          · have hsi : ∀ i:Fin a,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i1 then uCG else vCG)=if i=i1 then uCG else rG*vCG:=by
              intro i;
              by_cases h:i=i1
              · subst h;simp [hj]
              · simp [hj,h,Ne.symm h]
            simp_rw [hsi];rw [q49 (by omega:1 ≤ a) i1 uCG (rG*vCG),if_pos hj]
          · have hsi : ∀ i:Fin a,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i1 then uCG else vCG)=if i=i1 then pG*uCG else sG*vCG:=by
              intro i;
              by_cases h:i=i1
              · subst h;simp [hj,Ne.symm hj]
              · simp [hj,Ne.symm hj,h,Ne.symm h]
            simp_rw [hsi];rw [q49 (by omega:1 ≤ a) i1 (pG*uCG) (sG*vCG),if_neg hj]
        simp_rw [hs];rw [q49 (by omega:1 ≤ b) j1 (uCG+((a-1:ℕ):ℝ)*(rG*vCG))
          (pG*uCG+((a-1:ℕ):ℝ)*(sG*vCG)),ite_true]
        rw [ha1,hb1,hab1];ring
      · have hs : ∀ j:Fin b,∑ i:Fin a,K (Sum.inl (i1,j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inr i2)) =
            if j=j1 then vCG+rG*uCG+((a-2:ℕ):ℝ)*(rG*vCG)
            else pG*vCG+sG*uCG+((a-2:ℕ):ℝ)*(sG*vCG):=by
          intro j;simp only [K,q109]
          by_cases hj:j=j1
          · have hsi : ∀ i:Fin a,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i2 then uCG else vCG)=if i=i1 then vCG else if i=i2 then rG*uCG else rG*vCG:=by
              intro i;by_cases hi1:i=i1 <;> by_cases hi2:i=i2
              · subst hi1 hi2;exact absurd rfl hi
              · subst hi1;simp [hj,hi2,Ne.symm hi2]
              · subst hi2;simp [hj,hi1,Ne.symm hi1]
              · simp [hj,hi1,Ne.symm hi1,hi2,Ne.symm hi2]
            simp_rw [hsi];rw [q50 (by omega:2 ≤ a) hi vCG (rG*uCG) (rG*vCG),if_pos hj]
          · have hsi : ∀ i:Fin a,(if i1=i then if j1=j then 1 else pG else if j1=j then rG else sG) *
                (if i=i2 then uCG else vCG)=if i=i1 then pG*vCG else if i=i2 then sG*uCG else sG*vCG:=by
              intro i;by_cases hi1:i=i1 <;> by_cases hi2:i=i2
              · subst hi1 hi2;exact absurd rfl hi
              · subst hi1;simp [hj,Ne.symm hj,hi2,Ne.symm hi2]
              · subst hi2;simp [hj,Ne.symm hj,hi1,Ne.symm hi1]
              · simp [hj,Ne.symm hj,hi1,Ne.symm hi1,hi2,Ne.symm hi2]
            simp_rw [hsi];rw [q50 (by omega:2 ≤ a) hi (pG*vCG) (sG*uCG) (sG*vCG),if_neg hj]
        simp_rw [hs];rw [q49 (by omega:1 ≤ b) j1 (vCG+rG*uCG+((a-2:ℕ):ℝ)*(rG*vCG))
          (pG*vCG+sG*uCG+((a-2:ℕ):ℝ)*(sG*vCG)),if_neg hi]
        rw [ha2,hb1];ring
    have q167 : ∑ j:Fin b,K (Sum.inl (i1,j1)) (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i2)) =
        wRC*cR:=by
      simp only [K,q109]
      have hs : ∀ j:Fin b,(if j1=j then uRG else vRG)*wRC=if j=j1 then uRG*wRC else vRG*wRC:=by
        intro j;
        by_cases h:j=j1
        · subst h;simp
        · simp [h,Ne.symm h]
      simp_rw [hs];rw [q49 (by omega:1 ≤ b) j1 (uRG*wRC) (vRG*wRC)];dsimp [cR];ring
    have q168 : ∑ i:Fin a,K (Sum.inl (i1,j1)) (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i2)) =
        if i1=i2 then uCG+((a-1:ℕ):ℝ)*rC*vCG else vCG+rC*uCG+((a-2:ℕ):ℝ)*rC*vCG:=by
      simp only [K,q109]
      by_cases hi:i1=i2
      · subst hi
        have hs : ∀ i:Fin a,(if i1=i then uCG else vCG)*(if i=i1 then 1 else rC) =
            if i=i1 then uCG else vCG*rC:=by
          intro i;
          by_cases h:i=i1
          · subst h;simp
          · simp [h,Ne.symm h]
        simp_rw [hs];rw [q49 (by omega:1 ≤ a) i1 uCG (vCG*rC)];try simp only [ite_true,ite_false];ring
      · have hs : ∀ i:Fin a,(if i1=i then uCG else vCG)*(if i=i2 then 1 else rC) =
            if i=i1 then uCG*rC else if i=i2 then vCG else vCG*rC:=by
          intro i;by_cases h1:i=i1 <;> by_cases h2:i=i2
          · subst h1 h2;exact absurd rfl hi
          · subst h1;simp [h2,Ne.symm h2]
          · subst h2;simp [h1,Ne.symm h1]
          · simp [h1,Ne.symm h1,h2,Ne.symm h2]
        simp_rw [hs];rw [q50 (by omega:2 ≤ a) hi (uCG*rC) vCG (vCG*rC),if_neg hi];ring
    rw [q166,q167,q168]
    by_cases hi:i1=i2
    · rw [if_pos hi,if_pos hi];simp only [K,q109,if_pos hi,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he10 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
    · rw [if_neg hi,if_neg hi];simp only [K,q109,if_neg hi,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he11 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
lemma q117 (a b:ℕ) (ha:4 ≤ a) (hb:4 ≤ b)
    (pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk:ℝ)
    (heqs:q115 a b pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk)
    (j1:Fin b) (y:Fin b ⊕ Fin a) :
    let N:ℕ:=a*b+b+a
    let K:=q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC
    let cG:=1+((b-1:ℕ):ℝ)*pG+((a-1:ℕ):ℝ)*rG+(((a-1)*(b-1):ℕ):ℝ)*sG
    let cR:=uRG+((b-1:ℕ):ℝ)*vRG
    let cC:=uCG+((a-1:ℕ):ℝ)*vCG
    let KdG:=cG*dG+cR*dR+cC*dC
    let KdR:=(a:ℝ)*cR*dG+(1+((b-1:ℕ):ℝ)*pR)*dR+(a:ℝ)*wRC*dC
    let KdC:=(b:ℝ)*cC*dG+(b:ℝ)*wRC*dR+(1+((a-1:ℕ):ℝ)*rC)*dC
    (3*K (Sum.inr (Sum.inl j1)) (Sum.inr y)-K (Sum.inr (Sum.inl j1)) (Sum.inr y) ^ 3)/2 =
      4*((dG ^ 2*(∑ i:Fin a,∑ j:Fin b,K (Sum.inr (Sum.inl j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr y)) +
            dR ^ 2*(∑ j:Fin b,K (Sum.inr (Sum.inl j1)) (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) (Sum.inr y)) +
            dC ^ 2*(∑ i:Fin a,K (Sum.inr (Sum.inl j1)) (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) (Sum.inr y))) -
           KdR*(match y with | Sum.inl _=>KdR | Sum.inr _=>KdC)/(N:ℝ)):=by
  intro N K cG cR cC KdG KdR KdC
  have hN_pos:0 < N:=by dsimp [N];omega
  have hNR:(0:ℝ) < (N:ℝ):=Nat.cast_pos.mpr hN_pos
  have ha1:((a-1:ℕ):ℝ)=(a:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ a),Nat.cast_one]
  have hb1:((b-1:ℕ):ℝ)=(b:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ b),Nat.cast_one]
  have ha2:((a-2:ℕ):ℝ)=(a:ℝ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ a),Nat.cast_two]
  have hb2:((b-2:ℕ):ℝ)=(b:ℝ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ b),Nat.cast_two]
  have hab1:(((a-1)*(b-1):ℕ):ℝ)=((a:ℝ)-1)*((b:ℝ)-1):=by push_cast [ha1,hb1];rfl
  have hab2:(((a-2)*(b-2):ℕ):ℝ)=((a:ℝ)-2)*((b:ℝ)-2):=by push_cast [ha2,hb2];rfl
  have q165 : ∀ val lhs Kd1 Kd2 Kd1' Kd2' sxy sxy' : ℝ,
      ((N:ℝ)*(val-8*sxy')+8*Kd1'*Kd2'=0) →
      lhs=val/2→Kd1*Kd2=Kd1'*Kd2'→sxy=sxy'→lhs=4*(sxy-Kd1*Kd2/(N:ℝ)):=by
    intro val lhs Kd1 Kd2 Kd1' Kd2' sxy sxy' heq hl hkd hs
    rw [hl,hkd,hs]
    have hdiv:=congrArg (fun z=>z/(2*(N:ℝ))) heq
    simp only [zero_div] at hdiv
    field_simp [hNR.ne'] at hdiv ⊢
    linarith only [hdiv]
  rcases heqs with ⟨_,_,_,_,he4,he5,_,_,_,_,_,_,he12,_,_,_⟩
  rcases y with j2 | i2 <;> dsimp only
  ·
    have q166 : ∑ i:Fin a,∑ j:Fin b,K (Sum.inr (Sum.inl j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inl j2)) =
        if j1=j2 then (a:ℝ)*(uRG ^ 2+((b-1:ℕ):ℝ)*vRG ^ 2) else (a:ℝ)*(2*uRG*vRG+((b-2:ℕ):ℝ)*vRG ^ 2):=by
      simp only [K,q109]
      by_cases hj:j1=j2
      · subst hj
        have hs : ∑ j:Fin b,(if j1=j then uRG else vRG)*(if j=j1 then uRG else vRG) =
            uRG ^ 2+((b-1:ℕ):ℝ)*vRG ^ 2:=by
          have h1 : ∀ j:Fin b,(if j1=j then uRG else vRG)*(if j=j1 then uRG else vRG) =
              if j=j1 then uRG ^ 2 else vRG ^ 2:=by
            intro j;by_cases h:j=j1
            · subst h;simp;try ring
            · simp [h,Ne.symm h];try ring
          simp_rw [h1];rw [q49 (by omega:1 ≤ b) j1 (uRG ^ 2) (vRG ^ 2)]
        simp_rw [hs];rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ite_true]
      · have hs : ∑ j:Fin b,(if j1=j then uRG else vRG)*(if j=j2 then uRG else vRG) =
            2*uRG*vRG+((b-2:ℕ):ℝ)*vRG ^ 2:=by
          have h1 : ∀ j:Fin b,(if j1=j then uRG else vRG)*(if j=j2 then uRG else vRG) =
              if j=j1 then uRG*vRG else if j=j2 then vRG*uRG else vRG ^ 2:=by
            intro j;by_cases h1:j=j1 <;> by_cases h2:j=j2
            · subst h1 h2;exact absurd rfl hj
            · subst h1;simp [h2,Ne.symm h2];try ring
            · subst h2;simp [h1,Ne.symm h1];try ring
            · simp [h1,Ne.symm h1,h2,Ne.symm h2];try ring
          simp_rw [h1];rw [q50 (by omega:2 ≤ b) hj (uRG*vRG) (vRG*uRG) (vRG ^ 2)];ring
        rw [Finset.sum_congr rfl (fun _ _=>hs),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,if_neg hj]
    have q167 : ∑ j:Fin b,K (Sum.inr (Sum.inl j1)) (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j2)) =
        if j1=j2 then 1+((b-1:ℕ):ℝ)*pR ^ 2 else 2*pR+((b-2:ℕ):ℝ)*pR ^ 2:=by
      simp only [K,q109]
      by_cases hj:j1=j2
      · subst hj
        have hs : ∀ j:Fin b,(if j1=j then 1 else pR)*(if j=j1 then 1 else pR) =
            if j=j1 then 1 else pR ^ 2:=by
          intro j;
          by_cases h:j=j1
          · subst h;simp;try ring
          · simp [h,Ne.symm h];try ring
        simp_rw [hs];rw [q49 (by omega:1 ≤ b) j1 1 (pR ^ 2)];try simp only [ite_true,ite_false]
      · have hs : ∀ j:Fin b,(if j1=j then 1 else pR)*(if j=j2 then 1 else pR) =
            if j=j1 then pR else if j=j2 then pR else pR ^ 2:=by
          intro j;by_cases h1:j=j1 <;> by_cases h2:j=j2
          · subst h1 h2;exact absurd rfl hj
          · subst h1;simp [h2,Ne.symm h2];try ring
          · subst h2;simp [h1,Ne.symm h1];try ring
          · simp [h1,Ne.symm h1,h2,Ne.symm h2];try ring
        simp_rw [hs];rw [q50 (by omega:2 ≤ b) hj pR pR (pR ^ 2),if_neg hj];ring
    have q168 : ∑ i:Fin a,K (Sum.inr (Sum.inl j1)) (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j2)) =
        (a:ℝ)*wRC ^ 2:=by
      simp only [K,q109,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
    rw [q166,q167,q168]
    by_cases hj:j1=j2
    · rw [if_pos hj,if_pos hj];simp only [K,q109,if_pos hj,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he4 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
    · rw [if_neg hj,if_neg hj];simp only [K,q109,if_neg hj,ite_true,ite_false]
      exact q165 _ _ _ _ _ _ _ _ he5 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
  ·
    have q166 : ∑ i:Fin a,∑ j:Fin b,K (Sum.inr (Sum.inl j1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inr i2)) =
        cR*cC:=by
      simp only [K,q109]
      have hs : ∀ i:Fin a,∑ j:Fin b,(if j1=j then uRG else vRG)*(if i=i2 then uCG else vCG) =
          cR*(if i=i2 then uCG else vCG):=by
        intro i;simp_rw [← Finset.sum_mul]
        have h1 : ∀ j:Fin b,(if j1=j then uRG else vRG)=if j=j1 then uRG else vRG:=by
          intro j;
          by_cases h:j=j1
          · subst h;simp
          · simp [h,Ne.symm h]
        simp_rw [h1];rw [q49 (by omega:1 ≤ b) j1 uRG vRG]
      simp_rw [hs,← Finset.mul_sum]
      rw [q49 (by omega:1 ≤ a) i2 uCG vCG]
    have q167 : ∑ j:Fin b,K (Sum.inr (Sum.inl j1)) (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i2)) =
        wRC*(1+((b-1:ℕ):ℝ)*pR):=by
      simp only [K,q109]
      have hs : ∀ j:Fin b,(if j1=j then 1 else pR)*wRC=if j=j1 then wRC else pR*wRC:=by
        intro j;
        by_cases h:j=j1
        · subst h;simp
        · simp [h,Ne.symm h]
      simp_rw [hs];rw [q49 (by omega:1 ≤ b) j1 wRC (pR*wRC)];ring
    have q168 : ∑ i:Fin a,K (Sum.inr (Sum.inl j1)) (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i2)) =
        wRC*(1+((a-1:ℕ):ℝ)*rC):=by
      simp only [K,q109]
      have hs : ∀ i:Fin a,wRC*(if i=i2 then 1 else rC)=if i=i2 then wRC else wRC*rC:=by
        intro i;
        by_cases h:i=i2
        · subst h;simp
        · simp [h,Ne.symm h]
      simp_rw [hs];rw [q49 (by omega:1 ≤ a) i2 wRC (wRC*rC)];ring
    rw [q166,q167,q168];simp only [K,q109]
    exact q165 _ _ _ _ _ _ _ _ he12 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
lemma q118 (a b:ℕ) (ha:4 ≤ a) (hb:4 ≤ b)
    (pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk:ℝ)
    (heqs:q115 a b pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk)
    (i1 i2:Fin a) :
    let N:ℕ:=a*b+b+a
    let K:=q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC
    let cG:=1+((b-1:ℕ):ℝ)*pG+((a-1:ℕ):ℝ)*rG+(((a-1)*(b-1):ℕ):ℝ)*sG
    let cR:=uRG+((b-1:ℕ):ℝ)*vRG
    let cC:=uCG+((a-1:ℕ):ℝ)*vCG
    let KdG:=cG*dG+cR*dR+cC*dC
    let KdR:=(a:ℝ)*cR*dG+(1+((b-1:ℕ):ℝ)*pR)*dR+(a:ℝ)*wRC*dC
    let KdC:=(b:ℝ)*cC*dG+(b:ℝ)*wRC*dR+(1+((a-1:ℕ):ℝ)*rC)*dC
    (3*K (Sum.inr (Sum.inr i1)) (Sum.inr (Sum.inr i2))-K (Sum.inr (Sum.inr i1)) (Sum.inr (Sum.inr i2)) ^ 3)/2 =
      4*((dG ^ 2*(∑ i:Fin a,∑ j:Fin b,K (Sum.inr (Sum.inr i1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inr i2))) +
            dR ^ 2*(∑ j:Fin b,K (Sum.inr (Sum.inr i1)) (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i2))) +
            dC ^ 2*(∑ i:Fin a,K (Sum.inr (Sum.inr i1)) (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i2)))) -
           KdC*KdC/(N:ℝ)):=by
  intro N K cG cR cC KdG KdR KdC
  have hN_pos:0 < N:=by dsimp [N];omega
  have hNR:(0:ℝ) < (N:ℝ):=Nat.cast_pos.mpr hN_pos
  have ha1:((a-1:ℕ):ℝ)=(a:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ a),Nat.cast_one]
  have hb1:((b-1:ℕ):ℝ)=(b:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ b),Nat.cast_one]
  have ha2:((a-2:ℕ):ℝ)=(a:ℝ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ a),Nat.cast_two]
  have hb2:((b-2:ℕ):ℝ)=(b:ℝ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ b),Nat.cast_two]
  have hab1:(((a-1)*(b-1):ℕ):ℝ)=((a:ℝ)-1)*((b:ℝ)-1):=by push_cast [ha1,hb1];rfl
  have hab2:(((a-2)*(b-2):ℕ):ℝ)=((a:ℝ)-2)*((b:ℝ)-2):=by push_cast [ha2,hb2];rfl
  have q165 : ∀ val lhs Kd1 Kd2 Kd1' Kd2' sxy sxy' : ℝ,
      ((N:ℝ)*(val-8*sxy')+8*Kd1'*Kd2'=0) →
      lhs=val/2→Kd1*Kd2=Kd1'*Kd2'→sxy=sxy'→lhs=4*(sxy-Kd1*Kd2/(N:ℝ)):=by
    intro val lhs Kd1 Kd2 Kd1' Kd2' sxy sxy' heq hl hkd hs
    rw [hl,hkd,hs]
    have hdiv:=congrArg (fun z=>z/(2*(N:ℝ))) heq
    simp only [zero_div] at hdiv
    field_simp [hNR.ne'] at hdiv ⊢
    linarith only [hdiv]
  rcases heqs with ⟨_,_,_,_,_,_,he6,he7,_,_,_,_,_,_,_,_⟩
  have q166 : ∑ i:Fin a,∑ j:Fin b,K (Sum.inr (Sum.inr i1)) (Sum.inl (i,j))*K (Sum.inl (i,j)) (Sum.inr (Sum.inr i2)) =
      if i1=i2 then (b:ℝ)*(uCG ^ 2+((a-1:ℕ):ℝ)*vCG ^ 2) else (b:ℝ)*(2*uCG*vCG+((a-2:ℕ):ℝ)*vCG ^ 2):=by
    rw [Finset.sum_comm];simp only [K,q109]
    by_cases hi:i1=i2
    · subst hi
      have hs : ∑ i:Fin a,(if i1=i then uCG else vCG)*(if i=i1 then uCG else vCG) =
          uCG ^ 2+((a-1:ℕ):ℝ)*vCG ^ 2:=by
        have h1 : ∀ i:Fin a,(if i1=i then uCG else vCG)*(if i=i1 then uCG else vCG) =
            if i=i1 then uCG ^ 2 else vCG ^ 2:=by
          intro i;by_cases h:i=i1
          · subst h;simp;try ring
          · simp [h,Ne.symm h];try ring
        simp_rw [h1];rw [q49 (by omega:1 ≤ a) i1 (uCG ^ 2) (vCG ^ 2)]
      rw [Finset.sum_congr rfl (fun _ _=>hs),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,if_pos rfl]
    · have hs : ∑ i:Fin a,(if i1=i then uCG else vCG)*(if i=i2 then uCG else vCG) =
          2*uCG*vCG+((a-2:ℕ):ℝ)*vCG ^ 2:=by
        have h1 : ∀ i:Fin a,(if i1=i then uCG else vCG)*(if i=i2 then uCG else vCG) =
            if i=i1 then uCG*vCG else if i=i2 then vCG*uCG else vCG ^ 2:=by
          intro i;by_cases h1:i=i1 <;> by_cases h2:i=i2
          · subst h1 h2;exact absurd rfl hi
          · subst h1;simp [h2,Ne.symm h2];try ring
          · subst h2;simp [h1,Ne.symm h1];try ring
          · simp [h1,Ne.symm h1,h2,Ne.symm h2];try ring
        simp_rw [h1];rw [q50 (by omega:2 ≤ a) hi (uCG*vCG) (vCG*uCG) (vCG ^ 2)];ring
      rw [Finset.sum_congr rfl (fun _ _=>hs),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,if_neg hi]
  have q167 : ∑ j:Fin b,K (Sum.inr (Sum.inr i1)) (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i2)) =
      (b:ℝ)*wRC ^ 2:=by
    simp only [K,q109,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  have q168 : ∑ i:Fin a,K (Sum.inr (Sum.inr i1)) (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i2)) =
      if i1=i2 then 1+((a-1:ℕ):ℝ)*rC ^ 2 else 2*rC+((a-2:ℕ):ℝ)*rC ^ 2:=by
    simp only [K,q109]
    by_cases hi:i1=i2
    · subst hi
      have hs : ∀ i:Fin a,(if i1=i then 1 else rC)*(if i=i1 then 1 else rC) =
          if i=i1 then 1 else rC ^ 2:=by
        intro i;
        by_cases h:i=i1
        · subst h;simp;try ring
        · simp [h,Ne.symm h];try ring
      simp_rw [hs];rw [q49 (by omega:1 ≤ a) i1 1 (rC ^ 2)];try simp only [ite_true,ite_false]
    · have hs : ∀ i:Fin a,(if i1=i then 1 else rC)*(if i=i2 then 1 else rC) =
          if i=i1 then rC else if i=i2 then rC else rC ^ 2:=by
        intro i;by_cases h1:i=i1 <;> by_cases h2:i=i2
        · subst h1 h2;exact absurd rfl hi
        · subst h1;simp [h2,Ne.symm h2];try ring
        · subst h2;simp [h1,Ne.symm h1];try ring
        · simp [h1,Ne.symm h1,h2,Ne.symm h2];try ring
      simp_rw [hs];rw [q50 (by omega:2 ≤ a) hi rC rC (rC ^ 2),if_neg hi];ring
  rw [q166,q167,q168]
  by_cases hi:i1=i2
  · rw [if_pos hi,if_pos hi];simp only [K,q109,if_pos hi,ite_true,ite_false]
    exact q165 _ _ _ _ _ _ _ _ he6 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
  · rw [if_neg hi,if_neg hi];simp only [K,q109,if_neg hi,ite_true,ite_false]
    exact q165 _ _ _ _ _ _ _ _ he7 (by ring) (by dsimp only [KdG,KdR,KdC,cG,cR,cC];try ring) (by simp only [N,cR,cC,ha1,hb1,ha2,hb2,hab1,hab2];try ring)
lemma q119 (a b:ℕ) (ha:4 ≤ a) (hb:4 ≤ b)
    (pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk:ℝ)
    (hpG:1 < pG∧pG < 2) (hrG:1 < rG∧rG < 2) (hsG:1 < sG∧sG < 2)
    (hpR:1 < pR∧pR < 2) (hrC:1 < rC∧rC < 2)
    (huRG:1 < uRG∧uRG < 2) (hvRG:1 < vRG∧vRG < 2)
    (huCG:1 < uCG∧uCG < 2) (hvCG:1 < vCG∧vCG < 2)
    (hwRC:1 < wRC∧wRC < 2)
    (hdG:0 < dG) (hdR:0 < dR) (hdC:0 < dC)
    (hsGk:0 < sGk) (hsRk:0 < sRk) (hsCk:0 < sCk)
    (huvR:uRG ≠ vRG) (huvC:uCG ≠ vCG) (hpvR:pG ≠ vRG)
    (hrvC:rG ≠ vCG) (huRvC:uRG ≠ vCG)
    (hdetK0 :
      let cR:=uRG+((b-1:ℕ):ℝ)*vRG
      let cC:=uCG+((a-1:ℕ):ℝ)*vCG
      let k00:=1+((b-1:ℕ):ℝ)*pG+((a-1:ℕ):ℝ)*rG+(((a-1)*(b-1):ℕ):ℝ)*sG
      let k01:=(a:ℝ)*cR
      let k02:=(b:ℝ)*cC
      let k10:=cR
      let k11:=1+((b-1:ℕ):ℝ)*pR
      let k12:=(b:ℝ)*wRC
      let k20:=cC
      let k21:=(a:ℝ)*wRC
      let k22:=1+((a-1:ℕ):ℝ)*rC
      k00*(k11*k22-k12*k21)-k01*(k10*k22-k12*k20)+k02*(k10*k21-k11*k20) ≠ 0)
    (hdetKa :
      (1+((b-1:ℕ):ℝ)*pG-rG-((b-1:ℕ):ℝ)*sG)*(1-rC) -
        ((b:ℝ)*(uCG-vCG))*(uCG-vCG) ≠ 0)
    (hdetKb :
      (1-pG+((a-1:ℕ):ℝ)*rG-((a-1:ℕ):ℝ)*sG)*(1-pR) -
        ((a:ℝ)*(uRG-vRG))*(uRG-vRG) ≠ 0)
    (hkD:1-pG-rG+sG ≠ 0)
    (heqs:q115 a b pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk) :
    ∃ K:ShapeMatrix (a*b+b+a-1),
      HasRegularMorley K∧NoReflection K:=by
  let N:ℕ:=a*b+b+a
  have hN_pos:0 < N:=by dsimp [N];omega
  have hNm1:N-1+1=a*b+(b+a):=by dsimp [N];omega
  have hNR:(0:ℝ) < (N:ℝ):=Nat.cast_pos.mpr hN_pos
  let e:Fin (N-1+1) ≃ (Fin a × Fin b) ⊕ Fin b ⊕ Fin a :=
    (finCongr hNm1).trans ((finSumFinEquiv (m:=a*b) (n:=b+a)).symm.trans
      (Equiv.sumCongr finProdFinEquiv.symm (finSumFinEquiv (m:=b) (n:=a)).symm))
  let K:=q109 a b pG rG sG pR rC uRG vRG uCG vCG wRC
  let d:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a→ℝ:=fun x =>
    match x with | Sum.inl _=>dG | Sum.inr (Sum.inl _)=>dR | Sum.inr (Sum.inr _)=>dC
  let Svec:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a→ℝ:=fun x =>
    match x with | Sum.inl _=>sGk | Sum.inr (Sum.inl _)=>sRk | Sum.inr (Sum.inr _)=>sCk
  have ha1:((a-1:ℕ):ℝ)=(a:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ a),Nat.cast_one]
  have hb1:((b-1:ℕ):ℝ)=(b:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ b),Nat.cast_one]
  have ha2:((a-2:ℕ):ℝ)=(a:ℝ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ a),Nat.cast_two]
  have hb2:((b-2:ℕ):ℝ)=(b:ℝ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ b),Nat.cast_two]
  have hab1:(((a-1)*(b-1):ℕ):ℝ)=((a:ℝ)-1)*((b:ℝ)-1):=by push_cast [ha1,hb1];rfl
  have hab2:(((a-2)*(b-2):ℕ):ℝ)=((a:ℝ)-2)*((b:ℝ)-2):=by push_cast [ha2,hb2];rfl
  let cG:=1+((b-1:ℕ):ℝ)*pG+((a-1:ℕ):ℝ)*rG+(((a-1)*(b-1):ℕ):ℝ)*sG
  let cR:=uRG+((b-1:ℕ):ℝ)*vRG
  let cC:=uCG+((a-1:ℕ):ℝ)*vCG
  let KdG:=cG*dG+cR*dR+cC*dC
  let KdR:=(a:ℝ)*cR*dG+(1+((b-1:ℕ):ℝ)*pR)*dR+(a:ℝ)*wRC*dC
  let KdC:=(b:ℝ)*cC*dG+(b:ℝ)*wRC*dR+(1+((a-1:ℕ):ℝ)*rC)*dC
  have hKv : ∀ (wG wR wC:ℝ),
      let W:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a→ℝ:=fun z =>
        match z with | Sum.inl _=>wG | Sum.inr (Sum.inl _)=>wR | Sum.inr (Sum.inr _)=>wC
      (∀ i j,∑ z,K (Sum.inl (i,j)) z*W z=cG*wG+cR*wR+cC*wC) ∧
      (∀ j,∑ z,K (Sum.inr (Sum.inl j)) z*W z =
        (a:ℝ)*cR*wG+(1+((b-1:ℕ):ℝ)*pR)*wR+(a:ℝ)*wRC*wC) ∧
      (∀ i,∑ z,K (Sum.inr (Sum.inr i)) z*W z =
        (b:ℝ)*cC*wG+(b:ℝ)*wRC*wR+(1+((a-1:ℕ):ℝ)*rC)*wC):=by
    intro wG wR wC W
    refine ⟨?_,?_,?_⟩
    · intro i j
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
      have hG1 : ∑ x:Fin a × Fin b,K (Sum.inl (i,j)) (Sum.inl x)*W (Sum.inl x)=cG*wG:=by
        rw [Fintype.sum_prod_type]
        have hs : ∀ i' : Fin a,∑ j' : Fin b,K (Sum.inl (i,j)) (Sum.inl (i',j'))*wG =
            if i'=i then (1+((b-1:ℕ):ℝ)*pG)*wG else (rG+((b-1:ℕ):ℝ)*sG)*wG:=by
          intro i';simp only [K,q109]
          by_cases hi:i=i'
          · have hsj : ∀ j' : Fin b,(if i=i' then if j=j' then 1 else pG else if j=j' then rG else sG)*wG =
                if j'=j then 1*wG else pG*wG:=by
              intro j';by_cases hj:j=j'
              · subst hi hj;simp
              · subst hi;simp [hj,Ne.symm hj]
            simp_rw [hsj];rw [q49 (by omega:1 ≤ b) j (1*wG) (pG*wG),hb1];simp [hi];ring
          · have hsj : ∀ j' : Fin b,(if i=i' then if j=j' then 1 else pG else if j=j' then rG else sG)*wG =
                if j'=j then rG*wG else sG*wG:=by
              intro j';by_cases hj:j=j'
              · subst hj;simp [hi,Ne.symm hi]
              · simp [hi,Ne.symm hi,hj,Ne.symm hj]
            simp_rw [hsj];rw [q49 (by omega:1 ≤ b) j (rG*wG) (sG*wG),hb1];simp [hi,Ne.symm hi];ring
        change ∑ i' : Fin a,∑ j' : Fin b,K (Sum.inl (i,j)) (Sum.inl (i',j'))*wG=cG*wG
        simp_rw [hs]
        rw [q49 (by omega:1 ≤ a) i ((1+((b-1:ℕ):ℝ)*pG)*wG) ((rG+((b-1:ℕ):ℝ)*sG)*wG)]
        dsimp [cG];rw [ha1,hb1,hab1];ring
      have hR1 : ∑ j' : Fin b,K (Sum.inl (i,j)) (Sum.inr (Sum.inl j'))*W (Sum.inr (Sum.inl j'))=cR*wR:=by
        change ∑ j' : Fin b,(if j=j' then uRG else vRG)*wR=cR*wR
        have hs : ∀ j' : Fin b,(if j=j' then uRG else vRG)*wR=(if j'=j then uRG*wR else vRG*wR):=by
          intro j';by_cases h:j=j'
          · subst h;simp
          · simp [h,Ne.symm h]
        simp_rw [hs];rw [q49 (by omega:1 ≤ b) j (uRG*wR) (vRG*wR)];dsimp [cR];rw [hb1];ring
      have hC1 : ∑ i' : Fin a,K (Sum.inl (i,j)) (Sum.inr (Sum.inr i'))*W (Sum.inr (Sum.inr i'))=cC*wC:=by
        change ∑ i' : Fin a,(if i=i' then uCG else vCG)*wC=cC*wC
        have hs : ∀ i' : Fin a,(if i=i' then uCG else vCG)*wC=(if i'=i then uCG*wC else vCG*wC):=by
          intro i';by_cases h:i=i'
          · subst h;simp
          · simp [h,Ne.symm h]
        simp_rw [hs];rw [q49 (by omega:1 ≤ a) i (uCG*wC) (vCG*wC)];dsimp [cC];rw [ha1];ring
      rw [hG1,hR1,hC1];ring
    · intro j
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
      have hG1 : ∑ x:Fin a × Fin b,K (Sum.inr (Sum.inl j)) (Sum.inl x)*W (Sum.inl x)=(a:ℝ)*cR*wG:=by
        rw [Fintype.sum_prod_type]
        have hs : ∀ _i' : Fin a,∑ j' : Fin b,K (Sum.inr (Sum.inl j)) (Sum.inl (_i',j'))*wG=cR*wG:=by
          intro _;simp only [K,q109]
          have hsw : ∀ j' : Fin b,(if j=j' then uRG else vRG)*wG=(if j'=j then uRG*wG else vRG*wG):=by
            intro j';by_cases h:j=j'
            · subst h;simp
            · simp [h,Ne.symm h]
          simp_rw [hsw];rw [q49 (by omega:1 ≤ b) j (uRG*wG) (vRG*wG)];dsimp [cR];rw [hb1];ring
        change ∑ _i' : Fin a,∑ j' : Fin b,K (Sum.inr (Sum.inl j)) (Sum.inl (_i',j'))*wG=_
        simp_rw [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
      have hR1 : ∑ j' : Fin b,K (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j'))*W (Sum.inr (Sum.inl j')) =
          (1+((b-1:ℕ):ℝ)*pR)*wR:=by
        change ∑ j' : Fin b,(if j=j' then 1 else pR)*wR=_
        have hs : ∀ j' : Fin b,(if j=j' then 1 else pR)*wR=(if j'=j then 1*wR else pR*wR):=by
          intro j';by_cases h:j=j'
          · subst h;simp
          · simp [h,Ne.symm h]
        simp_rw [hs];rw [q49 (by omega:1 ≤ b) j (1*wR) (pR*wR)];rw [hb1];ring
      have hC1 : ∑ i' : Fin a,K (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr i'))*W (Sum.inr (Sum.inr i')) =
          (a:ℝ)*wRC*wC:=by
        simp [K,q109,W,Finset.sum_const,nsmul_eq_mul];ring
      rw [hG1,hR1,hC1];ring
    · intro i
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
      have hG1 : ∑ x:Fin a × Fin b,K (Sum.inr (Sum.inr i)) (Sum.inl x)*W (Sum.inl x)=(b:ℝ)*cC*wG:=by
        rw [Fintype.sum_prod_type_right]
        have hs : ∀ _j' : Fin b,∑ i' : Fin a,K (Sum.inr (Sum.inr i)) (Sum.inl (i',_j'))*wG=cC*wG:=by
          intro _;simp only [K,q109]
          have hsw : ∀ i' : Fin a,(if i=i' then uCG else vCG)*wG=(if i'=i then uCG*wG else vCG*wG):=by
            intro i';by_cases h:i=i'
            · subst h;simp
            · simp [h,Ne.symm h]
          simp_rw [hsw];rw [q49 (by omega:1 ≤ a) i (uCG*wG) (vCG*wG)];dsimp [cC];rw [ha1];ring
        change ∑ _j' : Fin b,∑ i' : Fin a,K (Sum.inr (Sum.inr i)) (Sum.inl (i',_j'))*wG=_
        simp_rw [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring
      have hR1 : ∑ j' : Fin b,K (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j'))*W (Sum.inr (Sum.inl j')) =
          (b:ℝ)*wRC*wR:=by
        simp [K,q109,W,Finset.sum_const,nsmul_eq_mul];ring
      have hC1 : ∑ i' : Fin a,K (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr i'))*W (Sum.inr (Sum.inr i')) =
          (1+((a-1:ℕ):ℝ)*rC)*wC:=by
        change ∑ i' : Fin a,(if i=i' then 1 else rC)*wC=_
        have hs : ∀ i' : Fin a,(if i=i' then 1 else rC)*wC=(if i'=i then 1*wC else rC*wC):=by
          intro i';by_cases h:i=i'
          · subst h;simp
          · simp [h,Ne.symm h]
        simp_rw [hs];rw [q49 (by omega:1 ≤ a) i (1*wC) (rC*wC)];rw [ha1];ring
      rw [hG1,hR1,hC1];ring
  have hKd : ∀ x,∑ p,d p*K x p=match x with | Sum.inl _=>KdG | Sum.inr (Sum.inl _)=>KdR | Sum.inr (Sum.inr _)=>KdC:=by
    have hK:=hKv dG dR dC
    intro x
    have hsym : ∑ p,d p*K x p=∑ p,K x p*d p:=Finset.sum_congr rfl fun p _=>mul_comm _ _
    rw [hsym]
    rcases x with ⟨i,j⟩ | j | i
    · exact hK.1 i j
    · exact hK.2.1 j
    · exact hK.2.2 i
  have hKd_col : ∀ y,∑ q,d q*K q y=match y with | Sum.inl _=>KdG | Sum.inr (Sum.inl _)=>KdR | Sum.inr (Sum.inr _)=>KdC:=by
    intro y
    have hs : ∑ q,d q*K q y=∑ q,d q*K y q:=Finset.sum_congr rfl fun q _=>by dsimp [K];rw [q110]
    rw [hs];exact hKd y
  have heqs':=heqs
  rcases heqs' with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hksG,hksR,hksC⟩
  have hgram : ∀ x y,(3*K x y-K x y ^ 3)/2 =
      4*(∑ p,d p ^ 2*K x p*K p y-(∑ p,d p*K x p)*(∑ q,d q*K q y)/(Fintype.card ((Fin a × Fin b) ⊕ Fin b ⊕ Fin a):ℝ)):=by
    have hcard:(Fintype.card ((Fin a × Fin b) ⊕ Fin b ⊕ Fin a):ℝ)=(N:ℝ):=by
      simp [N,Fintype.card_sum,Fintype.card_prod];ring
    have hsum_decomp : ∀ x y,∑ p:(Fin a × Fin b) ⊕ Fin b ⊕ Fin a,d p ^ 2*K x p*K p y =
        dG ^ 2*(∑ i:Fin a,∑ j:Fin b,K x (Sum.inl (i,j))*K (Sum.inl (i,j)) y) +
        dR ^ 2*(∑ j:Fin b,K x (Sum.inr (Sum.inl j))*K (Sum.inr (Sum.inl j)) y) +
        dC ^ 2*(∑ i:Fin a,K x (Sum.inr (Sum.inr i))*K (Sum.inr (Sum.inr i)) y):=by
      intro x' y'
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,← add_assoc]
      simp only [d,Finset.mul_sum]
      refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
      · refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
      · refine Finset.sum_congr rfl fun j _=>by ring
      · refine Finset.sum_congr rfl fun i _=>by ring
    have hgram_symm : ∀ x y,
        ((3*K x y-K x y ^ 3)/2 =
          4*(∑ p,d p ^ 2*K x p*K p y-(∑ p,d p*K x p)*(∑ q,d q*K q y)/(Fintype.card ((Fin a × Fin b) ⊕ Fin b ⊕ Fin a):ℝ))) →
        (3*K y x-K y x ^ 3)/2 =
          4*(∑ p,d p ^ 2*K y p*K p x-(∑ p,d p*K y p)*(∑ q,d q*K q x)/(Fintype.card ((Fin a × Fin b) ⊕ Fin b ⊕ Fin a):ℝ)):=by
      intro x y hxy
      rw [show K y x=K x y from q110 _ _ _ _ _ _ _ _ _ _ _ _ y x,hxy]
      congr 1;congr 1
      · refine Finset.sum_congr rfl fun p _=>?_
        dsimp [K];rw [q110 _ _ _ _ _ _ _ _ _ _ _ _ y p,q110 _ _ _ _ _ _ _ _ _ _ _ _ p x];ring
      · rw [show (∑ p,d p*K y p)=(∑ q,d q*K q y) from Finset.sum_congr rfl fun p _=>by dsimp [K];rw [q110],
            show (∑ q,d q*K q x)=(∑ p,d p*K x p) from Finset.sum_congr rfl fun q _=>by dsimp [K];rw [q110],
            mul_comm]
    have hG_any : ∀ i1 j1 y,
        (3*K (Sum.inl (i1,j1)) y-K (Sum.inl (i1,j1)) y ^ 3)/2 =
          4*(∑ p,d p ^ 2*K (Sum.inl (i1,j1)) p*K p y -
            (∑ p,d p*K (Sum.inl (i1,j1)) p)*(∑ q,d q*K q y)/(Fintype.card ((Fin a × Fin b) ⊕ Fin b ⊕ Fin a):ℝ)):=by
      intro i1 j1 y
      rw [hcard,hKd (Sum.inl (i1,j1)),hKd_col y,hsum_decomp (Sum.inl (i1,j1)) y]
      exact q116 a b ha hb pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk heqs i1 j1 y
    have hR_upper : ∀ j1 (y:Fin b ⊕ Fin a),
        (3*K (Sum.inr (Sum.inl j1)) (Sum.inr y)-K (Sum.inr (Sum.inl j1)) (Sum.inr y) ^ 3)/2 =
          4*(∑ p,d p ^ 2*K (Sum.inr (Sum.inl j1)) p*K p (Sum.inr y) -
            (∑ p,d p*K (Sum.inr (Sum.inl j1)) p)*(∑ q,d q*K q (Sum.inr y))/(Fintype.card ((Fin a × Fin b) ⊕ Fin b ⊕ Fin a):ℝ)):=by
      intro j1 y
      rw [hcard,hKd (Sum.inr (Sum.inl j1)),hKd_col (Sum.inr y),hsum_decomp (Sum.inr (Sum.inl j1)) (Sum.inr y)]
      rcases y with j2 | i2 <;> dsimp only <;>
        exact q117 a b ha hb pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk heqs j1 _
    intro x y
    rcases x with ⟨i1,j1⟩ | j1 | i1
    · exact hG_any i1 j1 y
    · rcases y with ⟨i2,j2⟩ | j2 | i2
      · exact hgram_symm _ _ (hG_any i2 j2 (Sum.inr (Sum.inl j1)))
      · exact hR_upper j1 (Sum.inl j2)
      · exact hR_upper j1 (Sum.inr i2)
    · rcases y with ⟨i2,j2⟩ | j2 | i2
      · exact hgram_symm _ _ (hG_any i2 j2 (Sum.inr (Sum.inr i1)))
      · exact hgram_symm _ _ (hR_upper j2 (Sum.inr i1))
      · rw [hcard,hKd (Sum.inr (Sum.inr i1)),hKd_col (Sum.inr (Sum.inr i2)),hsum_decomp (Sum.inr (Sum.inr i1)) (Sum.inr (Sum.inr i2))]
        exact q118 a b ha hb pG rG sG pR rC uRG vRG uCG vCG wRC dG dR dC sGk sRk sCk heqs i1 i2
  have hdKS : ∀ p,d p*(∑ b',K p b'*Svec b')=1:=by
    have hKs:=hKv sGk sRk sCk
    intro p
    rcases p with ⟨i,j⟩ | j | i
    · have:=hKs.1 i j;change dG*(∑ b',K (Sum.inl (i,j)) b'*Svec b')=1;rw [this];dsimp only [cG,cR,cC];linarith only [hksG]
    · have:=hKs.2.1 j;change dR*(∑ b',K (Sum.inr (Sum.inl j)) b'*Svec b')=1;rw [this];dsimp only [cR];linarith only [hksR]
    · have:=hKs.2.2 i;change dC*(∑ b',K (Sum.inr (Sum.inr i)) b'*Svec b')=1;rw [this];dsimp only [cC];linarith only [hksC]
  have hcard_ne:(Fintype.card ((Fin a × Fin b) ⊕ Fin b ⊕ Fin a):ℝ) ≠ 0:=by
    simp [Fintype.card_sum,Fintype.card_prod];positivity
  refine ⟨fun i j=>K (e i) (e j),?_,?_⟩
  · refine q41 e K d Svec
      (q110 a b pG rG sG pR rC uRG vRG uCG vCG wRC)
      (q111 a b pG rG sG pR rC uRG vRG uCG vCG wRC)
      (q112 a b pG rG sG pR rC uRG vRG uCG vCG wRC hpG hrG hsG hpR hrC huRG hvRG huCG hvCG hwRC)
      (fun x=>by rcases x with _ | _ | _ <;> assumption)
      (fun x=>by rcases x with _ | _ | _ <;> assumption)
      (q114 a b (by omega) (by omega) pG rG sG pR rC uRG vRG uCG vCG wRC hdetK0 hdetKa hdetKb hkD)
      hgram (q55 K d Svec hgram hdKS hcard_ne)
  · exact q42 e K
      (q113 a b (by omega) (by omega) pG rG sG pR rC uRG vRG uCG vCG wRC huvR huvC hpvR hrvC huRvC)
def q120 (a b S RInt:Nat) (x:List Int):List Jet × Jet × Jet × Jet × Jet :=
  let N:=a*b+b+a
  let pG:=jVar 0 (x.getD 0 0) 0 16 S
  let rG:=jVar 1 (x.getD 1 0) 0 16 S
  let sG:=jVar 2 (x.getD 2 0) 0 16 S
  let pR:=jVar 3 (x.getD 3 0) 0 16 S
  let rC:=jVar 4 (x.getD 4 0) 0 16 S
  let uRG:=jVar 5 (x.getD 5 0) 0 16 S
  let vRG:=jVar 6 (x.getD 6 0) 0 16 S
  let uCG:=jVar 7 (x.getD 7 0) 0 16 S
  let vCG:=jVar 8 (x.getD 8 0) 0 16 S
  let wRC:=jVar 9 (x.getD 9 0) 0 16 S
  let dG:=jVar 10 (x.getD 10 0) 0 16 S
  let dR:=jVar 11 (x.getD 11 0) 0 16 S
  let dC:=jVar 12 (x.getD 12 0) 0 16 S
  let sGk:=jVar 13 (x.getD 13 0) 0 16 S
  let sRk:=jVar 14 (x.getD 14 0) 0 16 S
  let sCk:=jVar 15 (x.getD 15 0) 0 16 S
  let one:=q19 (S:Int) 16
  let jm:=fun u v:Jet=>jMul u v S 0 RInt
  let fj:=fun z:Jet=>jSub (q21 3 z) (jm (jm z z) z)
  let cG:=jAdd one (jAdd (q21 (b-1:Nat) pG) (jAdd (q21 (a-1:Nat) rG) (q21 ((a-1)*(b-1):Nat) sG)))
  let cR:=jAdd uRG (q21 (b-1:Nat) vRG)
  let cC:=jAdd uCG (q21 (a-1:Nat) vCG)
  let KdG:=jAdd (jm cG dG) (jAdd (jm cR dR) (jm cC dC))
  let KdR:=jAdd (q21 (a:Int) (jm cR dG)) (jAdd (jm (jAdd one (q21 (b-1:Nat) pR)) dR) (q21 (a:Int) (jm wRC dC)))
  let KdC:=jAdd (q21 (b:Int) (jm cC dG)) (jAdd (q21 (b:Int) (jm wRC dR)) (jm (jAdd one (q21 (a-1:Nat) rC)) dC))
  let KsG:=jAdd (jm cG sGk) (jAdd (jm cR sRk) (jm cC sCk))
  let KsR:=jAdd (q21 (a:Int) (jm cR sGk)) (jAdd (jm (jAdd one (q21 (b-1:Nat) pR)) sRk) (q21 (a:Int) (jm wRC sCk)))
  let KsC:=jAdd (q21 (b:Int) (jm cC sGk)) (jAdd (q21 (b:Int) (jm wRC sRk)) (jm (jAdd one (q21 (a-1:Nat) rC)) sCk))
  let dG2:=jm dG dG;let dR2:=jm dR dR;let dC2:=jm dC dC
  let pG2:=jm pG pG;let rG2:=jm rG rG;let sG2:=jm sG sG
  let pR2:=jm pR pR;let rC2:=jm rC rC
  let uRG2:=jm uRG uRG;let vRG2:=jm vRG vRG
  let uCG2:=jm uCG uCG;let vCG2:=jm vCG vCG;let wRC2:=jm wRC wRC
  let Rsum:=jAdd uRG2 (q21 (b-1:Nat) vRG2)
  let Csum:=jAdd uCG2 (q21 (a-1:Nat) vCG2)
  let uvR:=jAdd (q21 2 (jm uRG vRG)) (q21 (b-2:Nat) vRG2)
  let uvC:=jAdd (q21 2 (jm uCG vCG)) (q21 (a-2:Nat) vCG2)
  let s_GG0:=jAdd (jm dG2 (jAdd one (jAdd (q21 (b-1:Nat) pG2) (jAdd (q21 (a-1:Nat) rG2) (q21 ((a-1)*(b-1):Nat) sG2)))))
    (jAdd (jm dR2 Rsum) (jm dC2 Csum))
  let s_GGp:=jAdd (jm dG2 (jAdd (q21 2 pG) (jAdd (q21 (b-2:Nat) pG2) (q21 (a-1:Nat) (jAdd (q21 2 (jm rG sG)) (q21 (b-2:Nat) sG2))))))
    (jAdd (jm dR2 uvR) (jm dC2 Csum))
  let s_GGr:=jAdd (jm dG2 (jAdd (q21 2 rG) (jAdd (q21 (a-2:Nat) rG2) (q21 (b-1:Nat) (jAdd (q21 2 (jm pG sG)) (q21 (a-2:Nat) sG2))))))
    (jAdd (jm dR2 Rsum) (jm dC2 uvC))
  let s_GGs:=jAdd (jm dG2 (jAdd (q21 2 sG) (jAdd (q21 2 (jm pG rG)) (jAdd (q21 (2*(b-2):Nat) (jm pG sG))
    (jAdd (q21 (2*(a-2):Nat) (jm rG sG)) (q21 ((a-2)*(b-2):Nat) sG2))))))
    (jAdd (jm dR2 uvR) (jm dC2 uvC))
  let s_RR0:=jAdd (jm dG2 (q21 (a:Int) Rsum)) (jAdd (jm dR2 (jAdd one (q21 (b-1:Nat) pR2))) (jm dC2 (q21 (a:Int) wRC2)))
  let s_RRp:=jAdd (jm dG2 (q21 (a:Int) uvR)) (jAdd (jm dR2 (jAdd (q21 2 pR) (q21 (b-2:Nat) pR2))) (jm dC2 (q21 (a:Int) wRC2)))
  let s_CC0:=jAdd (jm dG2 (q21 (b:Int) Csum)) (jAdd (jm dR2 (q21 (b:Int) wRC2)) (jm dC2 (jAdd one (q21 (a-1:Nat) rC2))))
  let s_CCr:=jAdd (jm dG2 (q21 (b:Int) uvC)) (jAdd (jm dR2 (q21 (b:Int) wRC2)) (jm dC2 (jAdd (q21 2 rC) (q21 (a-2:Nat) rC2))))
  let s_RGu:=jAdd (jm dG2 (jAdd uRG (jAdd (q21 (b-1:Nat) (jm vRG pG)) (jAdd (q21 (a-1:Nat) (jm uRG rG))
    (q21 ((a-1)*(b-1):Nat) (jm vRG sG)))))) (jAdd (jm dR2 (jAdd uRG (q21 (b-1:Nat) (jm pR vRG)))) (jm dC2 (jm wRC cC)))
  let s_RGv:=jAdd (jm dG2 (jAdd vRG (jAdd (jm uRG pG) (jAdd (q21 (b-2:Nat) (jm vRG pG)) (jAdd (q21 (a-1:Nat) (jm vRG rG))
    (q21 (a-1:Nat) (jAdd (jm uRG sG) (q21 (b-2:Nat) (jm vRG sG)))))))))
    (jAdd (jm dR2 (jAdd vRG (jAdd (jm pR uRG) (q21 (b-2:Nat) (jm pR vRG))))) (jm dC2 (jm wRC cC)))
  let s_CGu:=jAdd (jm dG2 (jAdd uCG (jAdd (q21 (a-1:Nat) (jm vCG rG)) (jAdd (q21 (b-1:Nat) (jm uCG pG))
    (q21 ((a-1)*(b-1):Nat) (jm vCG sG)))))) (jAdd (jm dR2 (jm wRC cR)) (jm dC2 (jAdd uCG (q21 (a-1:Nat) (jm rC vCG)))))
  let s_CGv:=jAdd (jm dG2 (jAdd vCG (jAdd (jm uCG rG) (jAdd (q21 (a-2:Nat) (jm vCG rG)) (jAdd (q21 (b-1:Nat) (jm vCG pG))
    (q21 (b-1:Nat) (jAdd (jm uCG sG) (q21 (a-2:Nat) (jm vCG sG)))))))))
    (jAdd (jm dR2 (jm wRC cR)) (jm dC2 (jAdd vCG (jAdd (jm rC uCG) (q21 (a-2:Nat) (jm rC vCG))))))
  let s_RC:=jAdd (jm dG2 (jm cR cC)) (jAdd (jm dR2 (jm wRC (jAdd one (q21 (b-1:Nat) pR)))) (jm dC2 (jm wRC (jAdd one (q21 (a-1:Nat) rC)))))
  let jets:=[
    jAdd (q21 (N:Int) (jSub (q21 2 one) (q21 8 s_GG0))) (q21 8 (jm KdG KdG)),
    jAdd (q21 (N:Int) (jSub (fj pG) (q21 8 s_GGp))) (q21 8 (jm KdG KdG)),
    jAdd (q21 (N:Int) (jSub (fj rG) (q21 8 s_GGr))) (q21 8 (jm KdG KdG)),
    jAdd (q21 (N:Int) (jSub (fj sG) (q21 8 s_GGs))) (q21 8 (jm KdG KdG)),
    jAdd (q21 (N:Int) (jSub (q21 2 one) (q21 8 s_RR0))) (q21 8 (jm KdR KdR)),
    jAdd (q21 (N:Int) (jSub (fj pR) (q21 8 s_RRp))) (q21 8 (jm KdR KdR)),
    jAdd (q21 (N:Int) (jSub (q21 2 one) (q21 8 s_CC0))) (q21 8 (jm KdC KdC)),
    jAdd (q21 (N:Int) (jSub (fj rC) (q21 8 s_CCr))) (q21 8 (jm KdC KdC)),
    jAdd (q21 (N:Int) (jSub (fj uRG) (q21 8 s_RGu))) (q21 8 (jm KdR KdG)),
    jAdd (q21 (N:Int) (jSub (fj vRG) (q21 8 s_RGv))) (q21 8 (jm KdR KdG)),
    jAdd (q21 (N:Int) (jSub (fj uCG) (q21 8 s_CGu))) (q21 8 (jm KdC KdG)),
    jAdd (q21 (N:Int) (jSub (fj vCG) (q21 8 s_CGv))) (q21 8 (jm KdC KdG)),
    jAdd (q21 (N:Int) (jSub (fj wRC) (q21 8 s_RC))) (q21 8 (jm KdR KdC)),
    jSub (jm dG KsG) one,jSub (jm dR KsR) one,jSub (jm dC KsC) one
  ]
  let k00:=cG;let k01:=q21 (a:Int) cR;let k02:=q21 (b:Int) cC
  let k10:=cR;let k11:=jAdd one (q21 (b-1:Nat) pR);let k12:=q21 (b:Int) wRC
  let k20:=cC;let k21:=q21 (a:Int) wRC;let k22:=jAdd one (q21 (a-1:Nat) rC)
  let detK0:=jAdd (jSub (jm k00 (jSub (jm k11 k22) (jm k12 k21))) (jm k01 (jSub (jm k10 k22) (jm k12 k20))))
    (jm k02 (jSub (jm k10 k21) (jm k11 k20)))
  let ka00:=jSub (jSub (jAdd one (q21 (b-1:Nat) pG)) rG) (q21 (b-1:Nat) sG)
  let detKa:=jSub (jm ka00 (jSub one rC)) (jm (q21 (b:Int) (jSub uCG vCG)) (jSub uCG vCG))
  let kb00:=jSub (jAdd (jSub one pG) (q21 (a-1:Nat) rG)) (q21 (a-1:Nat) sG)
  let detKb:=jSub (jm kb00 (jSub one pR)) (jm (q21 (a:Int) (jSub uRG vRG)) (jSub uRG vRG))
  let kD:=jAdd (jSub (jSub one pG) rG) sG
  (jets,detK0,detKa,detKb,kD)
def q121 (k m S Sc RInt:Nat) (x:List Int) (C:List (List Int)):Bool :=
  let a:=k-1;let b:=m-1
  let built:=q120 a b S RInt x
  let jets:=built.1
  let detK0:=built.2.1;let detKa:=built.2.2.1;let detKb:=built.2.2.2.1;let kD:=built.2.2.2.2
  let bw12:=fun i:Nat=>decide ((S:Int) < x.getD i 0-RInt) && decide (x.getD i 0+(RInt:Int) < 2*S)
  let pos:=fun i:Nat=>decide ((RInt:Int) < x.getD i 0)
  let gap:=fun i j:Nat=>decide (2*RInt < (x.getD i 0-x.getD j 0).natAbs)
  decide (0 < S) && decide (5 ≤ k) && decide (5 ≤ m) &&
  q25 16 S Sc 0 RInt C jets &&
  bw12 0 && bw12 1 && bw12 2 && bw12 3 && bw12 4 && bw12 5 && bw12 6 && bw12 7 && bw12 8 && bw12 9 &&
  pos 10 && pos 11 && pos 12 && pos 13 && pos 14 && pos 15 &&
  gap 5 6 && gap 7 8 && gap 0 6 && gap 1 8 && gap 5 8 &&
  decide (q43 S 0 RInt detK0 < detK0.val.natAbs) &&
  decide (q43 S 0 RInt detKa < detKa.val.natAbs) &&
  decide (q43 S 0 RInt detKb < detKb.val.natAbs) &&
  decide (q43 S 0 RInt kD < kD.val.natAbs)
set_option maxHeartbeats 600000 in
lemma q122 (k m S Sc RInt:Nat) (x:List Int) (C:List (List Int))
    (hcert:q121 k m S Sc RInt x C=true) :
    ∃ K:ShapeMatrix ((k-1)*(m-1)+(m-1)+(k-1)-1),
      HasRegularMorley K∧NoReflection K:=by
  simp only [q121,Bool.and_eq_true,decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hS,hk⟩,hm⟩,hban⟩,
    ⟨hb0a,hb0b⟩⟩,⟨hb1a,hb1b⟩⟩,⟨hb2a,hb2b⟩⟩,⟨hb3a,hb3b⟩⟩,⟨hb4a,hb4b⟩⟩,
    ⟨hb5a,hb5b⟩⟩,⟨hb6a,hb6b⟩⟩,⟨hb7a,hb7b⟩⟩,⟨hb8a,hb8b⟩⟩,⟨hb9a,hb9b⟩⟩,
    hpos10⟩,hpos11⟩,hpos12⟩,hpos13⟩,hpos14⟩,hpos15⟩,
    hg56⟩,hg78⟩,hg06⟩,hg18⟩,hg58⟩,
    hdK0⟩,hdKa⟩,hdKb⟩,hdkD⟩
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  let a:=k-1;let b:=m-1;let N:=a*b+b+a
  let f:Fin 16→ℝ→(Fin 16→ℝ)→ℝ:=fun i _ u=>(x.getD i.1 0:ℝ)/S+u i
  have hv : ∀ i:Fin 16,q56 S 0 RInt (jVar i.1 (x.getD i.1 0) 0 16 S) (f i):=by
    intro i;simpa [f] using q28 (m:=16) (hInt:=0) (RInt:=RInt) hS i (x.getD i.1 0) 0
  have hv0:=hv ⟨0,by decide⟩;have hv1:=hv ⟨1,by decide⟩;have hv2:=hv ⟨2,by decide⟩;have hv3:=hv ⟨3,by decide⟩
  have hv4:=hv ⟨4,by decide⟩;have hv5:=hv ⟨5,by decide⟩;have hv6:=hv ⟨6,by decide⟩;have hv7:=hv ⟨7,by decide⟩
  have hv8:=hv ⟨8,by decide⟩;have hv9:=hv ⟨9,by decide⟩;have hv10:=hv ⟨10,by decide⟩;have hv11:=hv ⟨11,by decide⟩
  have hv12:=hv ⟨12,by decide⟩;have hv13:=hv ⟨13,by decide⟩;have hv14:=hv ⟨14,by decide⟩;have hv15:=hv ⟨15,by decide⟩
  have hvOne:q56 (m:=16) S 0 RInt (q19 (S:Int) 16) (fun _ _=>(1:ℝ)):=by
    have hv':=q26 (m:=16) (S:=S) (hInt:=0) (RInt:=RInt) (S:Int)
    simpa [hSR.ne'] using hv'
  let zf0:=f ⟨0,by decide⟩;let zf1:=f ⟨1,by decide⟩;let zf2:=f ⟨2,by decide⟩
  let zf3:=f ⟨3,by decide⟩;let zf4:=f ⟨4,by decide⟩;let zf5:=f ⟨5,by decide⟩
  let zf6:=f ⟨6,by decide⟩;let zf7:=f ⟨7,by decide⟩;let zf8:=f ⟨8,by decide⟩
  let zf9:=f ⟨9,by decide⟩;let zf10:=f ⟨10,by decide⟩;let zf11:=f ⟨11,by decide⟩
  let zf12:=f ⟨12,by decide⟩;let zf13:=f ⟨13,by decide⟩;let zf14:=f ⟨14,by decide⟩;let zf15:=f ⟨15,by decide⟩
  let zf16:=fun d u=>1+((b-1:ℕ):ℝ)*zf0 d u+((a-1:ℕ):ℝ)*zf1 d u+(((a-1)*(b-1):ℕ):ℝ)*zf2 d u
  let zf17:=fun d u=>zf5 d u+((b-1:ℕ):ℝ)*zf6 d u
  let zf18:=fun d u=>zf7 d u+((a-1:ℕ):ℝ)*zf8 d u
  let zf19:=fun d u=>zf16 d u*zf10 d u+zf17 d u*zf11 d u+zf18 d u*zf12 d u
  let zf20:=fun d u=>(a:ℝ)*zf17 d u*zf10 d u+(1+((b-1:ℕ):ℝ)*zf3 d u)*zf11 d u+(a:ℝ)*zf9 d u*zf12 d u
  let zf21:=fun d u=>(b:ℝ)*zf18 d u*zf10 d u+(b:ℝ)*zf9 d u*zf11 d u+(1+((a-1:ℕ):ℝ)*zf4 d u)*zf12 d u
  let zf22:=fun d u=>zf16 d u*zf13 d u+zf17 d u*zf14 d u+zf18 d u*zf15 d u
  let zf23:=fun d u=>(a:ℝ)*zf17 d u*zf13 d u+(1+((b-1:ℕ):ℝ)*zf3 d u)*zf14 d u+(a:ℝ)*zf9 d u*zf15 d u
  let zf24:=fun d u=>(b:ℝ)*zf18 d u*zf13 d u+(b:ℝ)*zf9 d u*zf14 d u+(1+((a-1:ℕ):ℝ)*zf4 d u)*zf15 d u
  let zf25:=fun d u=>zf5 d u ^ 2+((b-1:ℕ):ℝ)*zf6 d u ^ 2
  let zf26:=fun d u=>zf7 d u ^ 2+((a-1:ℕ):ℝ)*zf8 d u ^ 2
  let zf27:=fun d u=>2*zf5 d u*zf6 d u+((b-2:ℕ):ℝ)*zf6 d u ^ 2
  let zf28:=fun d u=>2*zf7 d u*zf8 d u+((a-2:ℕ):ℝ)*zf8 d u ^ 2
  let zf29:=fun d u=>zf10 d u ^ 2*(1+((b-1:ℕ):ℝ)*zf0 d u ^ 2+((a-1:ℕ):ℝ)*zf1 d u ^ 2 +
      (((a-1)*(b-1):ℕ):ℝ)*zf2 d u ^ 2)+zf11 d u ^ 2*zf25 d u+zf12 d u ^ 2*zf26 d u
  let zf30:=fun d u=>zf10 d u ^ 2*(2*zf0 d u+((b-2:ℕ):ℝ)*zf0 d u ^ 2 +
      ((a-1:ℕ):ℝ)*(2*zf1 d u*zf2 d u+((b-2:ℕ):ℝ)*zf2 d u ^ 2))+zf11 d u ^ 2*zf27 d u+zf12 d u ^ 2*zf26 d u
  let zf31:=fun d u=>zf10 d u ^ 2*(2*zf1 d u+((a-2:ℕ):ℝ)*zf1 d u ^ 2 +
      ((b-1:ℕ):ℝ)*(2*zf0 d u*zf2 d u+((a-2:ℕ):ℝ)*zf2 d u ^ 2))+zf11 d u ^ 2*zf25 d u+zf12 d u ^ 2*zf28 d u
  let zf32:=fun d u=>zf10 d u ^ 2*(2*zf2 d u+2*zf0 d u*zf1 d u+(2*(b-2):ℕ)*(zf0 d u*zf2 d u) +
      (2*(a-2):ℕ)*(zf1 d u*zf2 d u)+(((a-2)*(b-2):ℕ):ℝ)*zf2 d u ^ 2)+zf11 d u ^ 2*zf27 d u+zf12 d u ^ 2*zf28 d u
  let zf33:=fun d u=>zf10 d u ^ 2*(a:ℝ)*zf25 d u+zf11 d u ^ 2*(1+((b-1:ℕ):ℝ)*zf3 d u ^ 2)+zf12 d u ^ 2*(a:ℝ)*zf9 d u ^ 2
  let zf34:=fun d u=>zf10 d u ^ 2*(a:ℝ)*zf27 d u+zf11 d u ^ 2*(2*zf3 d u+((b-2:ℕ):ℝ)*zf3 d u ^ 2)+zf12 d u ^ 2*(a:ℝ)*zf9 d u ^ 2
  let zf35:=fun d u=>zf10 d u ^ 2*(b:ℝ)*zf26 d u+zf11 d u ^ 2*(b:ℝ)*zf9 d u ^ 2+zf12 d u ^ 2*(1+((a-1:ℕ):ℝ)*zf4 d u ^ 2)
  let zf36:=fun d u=>zf10 d u ^ 2*(b:ℝ)*zf28 d u+zf11 d u ^ 2*(b:ℝ)*zf9 d u ^ 2+zf12 d u ^ 2*(2*zf4 d u+((a-2:ℕ):ℝ)*zf4 d u ^ 2)
  let zf37:=fun d u=>zf10 d u ^ 2*(zf5 d u+((b-1:ℕ):ℝ)*zf6 d u*zf0 d u+((a-1:ℕ):ℝ)*zf5 d u*zf1 d u +
      (((a-1)*(b-1):ℕ):ℝ)*zf6 d u*zf2 d u)+zf11 d u ^ 2*(zf5 d u+((b-1:ℕ):ℝ)*zf3 d u*zf6 d u)+zf12 d u ^ 2*zf9 d u*zf18 d u
  let zf38:=fun d u=>zf10 d u ^ 2*(zf6 d u+zf5 d u*zf0 d u+((b-2:ℕ):ℝ)*zf6 d u*zf0 d u+((a-1:ℕ):ℝ)*zf6 d u*zf1 d u +
      ((a-1:ℕ):ℝ)*(zf5 d u*zf2 d u+((b-2:ℕ):ℝ)*zf6 d u*zf2 d u)) +
      zf11 d u ^ 2*(zf6 d u+zf3 d u*zf5 d u+((b-2:ℕ):ℝ)*zf3 d u*zf6 d u)+zf12 d u ^ 2*zf9 d u*zf18 d u
  let zf39:=fun d u=>zf10 d u ^ 2*(zf7 d u+((a-1:ℕ):ℝ)*zf8 d u*zf1 d u+((b-1:ℕ):ℝ)*zf7 d u*zf0 d u +
      (((a-1)*(b-1):ℕ):ℝ)*zf8 d u*zf2 d u)+zf11 d u ^ 2*zf9 d u*zf17 d u+zf12 d u ^ 2*(zf7 d u+((a-1:ℕ):ℝ)*zf4 d u*zf8 d u)
  let zf40:=fun d u=>zf10 d u ^ 2*(zf8 d u+zf7 d u*zf1 d u+((a-2:ℕ):ℝ)*zf8 d u*zf1 d u+((b-1:ℕ):ℝ)*zf8 d u*zf0 d u +
      ((b-1:ℕ):ℝ)*(zf7 d u*zf2 d u+((a-2:ℕ):ℝ)*zf8 d u*zf2 d u)) +
      zf11 d u ^ 2*zf9 d u*zf17 d u+zf12 d u ^ 2*(zf8 d u+zf4 d u*zf7 d u+((a-2:ℕ):ℝ)*zf4 d u*zf8 d u)
  let zf41:=fun d u=>zf10 d u ^ 2*zf17 d u*zf18 d u+zf11 d u ^ 2*zf9 d u*(1+((b-1:ℕ):ℝ)*zf3 d u) +
      zf12 d u ^ 2*zf9 d u*(1+((a-1:ℕ):ℝ)*zf4 d u)
  let F:ℝ→(Fin 16→ℝ)→(Fin 16→ℝ):=fun d u i =>
    match i.1 with
    | 0=>(N:ℝ)*(2-8*zf29 d u)+8*zf19 d u*zf19 d u
    | 1=>(N:ℝ)*((3*zf0 d u-zf0 d u ^ 3)-8*zf30 d u)+8*zf19 d u*zf19 d u
    | 2=>(N:ℝ)*((3*zf1 d u-zf1 d u ^ 3)-8*zf31 d u)+8*zf19 d u*zf19 d u
    | 3=>(N:ℝ)*((3*zf2 d u-zf2 d u ^ 3)-8*zf32 d u)+8*zf19 d u*zf19 d u
    | 4=>(N:ℝ)*(2-8*zf33 d u)+8*zf20 d u*zf20 d u
    | 5=>(N:ℝ)*((3*zf3 d u-zf3 d u ^ 3)-8*zf34 d u)+8*zf20 d u*zf20 d u
    | 6=>(N:ℝ)*(2-8*zf35 d u)+8*zf21 d u*zf21 d u
    | 7=>(N:ℝ)*((3*zf4 d u-zf4 d u ^ 3)-8*zf36 d u)+8*zf21 d u*zf21 d u
    | 8=>(N:ℝ)*((3*zf5 d u-zf5 d u ^ 3)-8*zf37 d u)+8*zf20 d u*zf19 d u
    | 9=>(N:ℝ)*((3*zf6 d u-zf6 d u ^ 3)-8*zf38 d u)+8*zf20 d u*zf19 d u
    | 10=>(N:ℝ)*((3*zf7 d u-zf7 d u ^ 3)-8*zf39 d u)+8*zf21 d u*zf19 d u
    | 11=>(N:ℝ)*((3*zf8 d u-zf8 d u ^ 3)-8*zf40 d u)+8*zf21 d u*zf19 d u
    | 12=>(N:ℝ)*((3*zf9 d u-zf9 d u ^ 3)-8*zf41 d u)+8*zf20 d u*zf21 d u
    | 13=>zf10 d u*zf22 d u-1
    | 14=>zf11 d u*zf23 d u-1
    | _=>zf12 d u*zf24 d u-1
  let j0:=jVar 0 (x.getD 0 0) 0 16 S;let j1:=jVar 1 (x.getD 1 0) 0 16 S
  let j2:=jVar 2 (x.getD 2 0) 0 16 S;let j3:=jVar 3 (x.getD 3 0) 0 16 S
  let j4:=jVar 4 (x.getD 4 0) 0 16 S;let j5:=jVar 5 (x.getD 5 0) 0 16 S
  let j6:=jVar 6 (x.getD 6 0) 0 16 S;let j7:=jVar 7 (x.getD 7 0) 0 16 S
  let j8:=jVar 8 (x.getD 8 0) 0 16 S;let j9:=jVar 9 (x.getD 9 0) 0 16 S
  let j10:=jVar 10 (x.getD 10 0) 0 16 S;let j11:=jVar 11 (x.getD 11 0) 0 16 S
  let j12:=jVar 12 (x.getD 12 0) 0 16 S;let j13:=jVar 13 (x.getD 13 0) 0 16 S
  let j14:=jVar 14 (x.getD 14 0) 0 16 S;let j15:=jVar 15 (x.getD 15 0) 0 16 S
  let one:=q19 (S:Int) 16
  let jm:=fun u v:Jet=>jMul u v S 0 RInt
  let cGj:=jAdd one (jAdd (q21 (b-1:Nat) j0) (jAdd (q21 (a-1:Nat) j1) (q21 ((a-1)*(b-1):Nat) j2)))
  let cRj:=jAdd j5 (q21 (b-1:Nat) j6)
  let cCj:=jAdd j7 (q21 (a-1:Nat) j8)
  have hvcG:q56 S 0 RInt cGj zf16:=by
    have hv':=q31 hvOne (q31 (q33 ((b-1:Nat):Int) hv0) (q31 (q33 ((a-1:Nat):Int) hv1) (q33 (((a-1)*(b-1):Nat):Int) hv2)))
    exact (hv').congr_fn fun d u=>by dsimp only [zf16,zf0,zf1,zf2];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvcR:q56 S 0 RInt cRj zf17:=by
    have hv':=q31 hv5 (q33 ((b-1:Nat):Int) hv6)
    exact (hv').congr_fn fun d u=>by dsimp only [zf17,zf5,zf6];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvcC:q56 S 0 RInt cCj zf18:=by
    have hv':=q31 hv7 (q33 ((a-1:Nat):Int) hv8)
    exact (hv').congr_fn fun d u=>by dsimp only [zf18,zf7,zf8];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  let KdGj:=jAdd (jm cGj j10) (jAdd (jm cRj j11) (jm cCj j12))
  let KdRj:=jAdd (q21 (a:Int) (jm cRj j10)) (jAdd (jm (jAdd one (q21 (b-1:Nat) j3)) j11) (q21 (a:Int) (jm j9 j12)))
  let KdCj:=jAdd (q21 (b:Int) (jm cCj j10)) (jAdd (q21 (b:Int) (jm j9 j11)) (jm (jAdd one (q21 (a-1:Nat) j4)) j12))
  have hvKdG:q56 S 0 RInt KdGj zf19:=by
    have hv':=q31 (q36 hS hvcG hv10) (q31 (q36 hS hvcR hv11) (q36 hS hvcC hv12))
    exact (hv').congr_fn fun d u=>by dsimp only [zf19,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvKdR:q56 S 0 RInt KdRj zf20:=by
    have hv':=q31 (q33 (a:Int) (q36 hS hvcR hv10))
      (q31 (q36 hS (q31 hvOne (q33 ((b-1:Nat):Int) hv3)) hv11) (q33 (a:Int) (q36 hS hv9 hv12)))
    exact (hv').congr_fn fun d u=>by dsimp only [zf20,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvKdC:q56 S 0 RInt KdCj zf21:=by
    have hv':=q31 (q33 (b:Int) (q36 hS hvcC hv10))
      (q31 (q33 (b:Int) (q36 hS hv9 hv11)) (q36 hS (q31 hvOne (q33 ((a-1:Nat):Int) hv4)) hv12))
    exact (hv').congr_fn fun d u=>by dsimp only [zf21,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  let KsGj:=jAdd (jm cGj j13) (jAdd (jm cRj j14) (jm cCj j15))
  let KsRj:=jAdd (q21 (a:Int) (jm cRj j13)) (jAdd (jm (jAdd one (q21 (b-1:Nat) j3)) j14) (q21 (a:Int) (jm j9 j15)))
  let KsCj:=jAdd (q21 (b:Int) (jm cCj j13)) (jAdd (q21 (b:Int) (jm j9 j14)) (jm (jAdd one (q21 (a-1:Nat) j4)) j15))
  have hvKsG:q56 S 0 RInt KsGj zf22:=by
    have hv':=q31 (q36 hS hvcG hv13) (q31 (q36 hS hvcR hv14) (q36 hS hvcC hv15))
    exact (hv').congr_fn fun d u=>by dsimp only [zf22,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvKsR:q56 S 0 RInt KsRj zf23:=by
    have hv':=q31 (q33 (a:Int) (q36 hS hvcR hv13))
      (q31 (q36 hS (q31 hvOne (q33 ((b-1:Nat):Int) hv3)) hv14) (q33 (a:Int) (q36 hS hv9 hv15)))
    exact (hv').congr_fn fun d u=>by dsimp only [zf23,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvKsC:q56 S 0 RInt KsCj zf24:=by
    have hv':=q31 (q33 (b:Int) (q36 hS hvcC hv13))
      (q31 (q33 (b:Int) (q36 hS hv9 hv14)) (q36 hS (q31 hvOne (q33 ((a-1:Nat):Int) hv4)) hv15))
    exact (hv').congr_fn fun d u=>by dsimp only [zf24,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  let dG2j:=jm j10 j10;let dR2j:=jm j11 j11;let dC2j:=jm j12 j12
  let pG2j:=jm j0 j0;let rG2j:=jm j1 j1;let sG2j:=jm j2 j2
  let pR2j:=jm j3 j3;let rC2j:=jm j4 j4
  let uRG2j:=jm j5 j5;let vRG2j:=jm j6 j6;let uCG2j:=jm j7 j7;let vCG2j:=jm j8 j8;let wRC2j:=jm j9 j9
  have hvdG2:q56 S 0 RInt dG2j (fun d u=>zf10 d u ^ 2):=by
    exact (q36 hS hv10 hv10).congr_fn fun d u=>by ring
  have hvdR2:q56 S 0 RInt dR2j (fun d u=>zf11 d u ^ 2):=by
    exact (q36 hS hv11 hv11).congr_fn fun d u=>by ring
  have hvdC2:q56 S 0 RInt dC2j (fun d u=>zf12 d u ^ 2):=by
    exact (q36 hS hv12 hv12).congr_fn fun d u=>by ring
  have hvpG2:q56 S 0 RInt pG2j (fun d u=>zf0 d u ^ 2):=by
    exact (q36 hS hv0 hv0).congr_fn fun d u=>by ring
  have hvrG2:q56 S 0 RInt rG2j (fun d u=>zf1 d u ^ 2):=by
    exact (q36 hS hv1 hv1).congr_fn fun d u=>by ring
  have hvsG2:q56 S 0 RInt sG2j (fun d u=>zf2 d u ^ 2):=by
    exact (q36 hS hv2 hv2).congr_fn fun d u=>by ring
  have hvpR2:q56 S 0 RInt pR2j (fun d u=>zf3 d u ^ 2):=by
    exact (q36 hS hv3 hv3).congr_fn fun d u=>by ring
  have hvrC2:q56 S 0 RInt rC2j (fun d u=>zf4 d u ^ 2):=by
    exact (q36 hS hv4 hv4).congr_fn fun d u=>by ring
  have hvuRG2:q56 S 0 RInt uRG2j (fun d u=>zf5 d u ^ 2):=by
    exact (q36 hS hv5 hv5).congr_fn fun d u=>by ring
  have hvvRG2:q56 S 0 RInt vRG2j (fun d u=>zf6 d u ^ 2):=by
    exact (q36 hS hv6 hv6).congr_fn fun d u=>by ring
  have hvuCG2:q56 S 0 RInt uCG2j (fun d u=>zf7 d u ^ 2):=by
    exact (q36 hS hv7 hv7).congr_fn fun d u=>by ring
  have hvvCG2:q56 S 0 RInt vCG2j (fun d u=>zf8 d u ^ 2):=by
    exact (q36 hS hv8 hv8).congr_fn fun d u=>by ring
  have hvwRC2:q56 S 0 RInt wRC2j (fun d u=>zf9 d u ^ 2):=by
    exact (q36 hS hv9 hv9).congr_fn fun d u=>by ring
  let Rsumj:=jAdd uRG2j (q21 (b-1:Nat) vRG2j)
  let Csumj:=jAdd uCG2j (q21 (a-1:Nat) vCG2j)
  let uvRj:=jAdd (q21 2 (jm j5 j6)) (q21 (b-2:Nat) vRG2j)
  let uvCj:=jAdd (q21 2 (jm j7 j8)) (q21 (a-2:Nat) vCG2j)
  have hvRsum:q56 S 0 RInt Rsumj zf25:=by
    have hv':=q31 hvuRG2 (q33 ((b-1:Nat):Int) hvvRG2)
    exact (hv').congr_fn fun d u=>by dsimp only [zf25,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvCsum:q56 S 0 RInt Csumj zf26:=by
    have hv':=q31 hvuCG2 (q33 ((a-1:Nat):Int) hvvCG2)
    exact (hv').congr_fn fun d u=>by dsimp only [zf26,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvuvR:q56 S 0 RInt uvRj zf27:=by
    have hv':=q31 (q33 2 (q36 hS hv5 hv6)) (q33 ((b-2:Nat):Int) hvvRG2)
    exact (hv').congr_fn fun d u=>by dsimp only [zf27,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvuvC:q56 S 0 RInt uvCj zf28:=by
    have hv':=q31 (q33 2 (q36 hS hv7 hv8)) (q33 ((a-2:Nat):Int) hvvCG2)
    exact (hv').congr_fn fun d u=>by dsimp only [zf28,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  let s_GG0j:=jAdd (jm dG2j (jAdd one (jAdd (q21 (b-1:Nat) pG2j) (jAdd (q21 (a-1:Nat) rG2j) (q21 ((a-1)*(b-1):Nat) sG2j)))))
    (jAdd (jm dR2j Rsumj) (jm dC2j Csumj))
  let s_GGpj:=jAdd (jm dG2j (jAdd (q21 2 j0) (jAdd (q21 (b-2:Nat) pG2j) (q21 (a-1:Nat) (jAdd (q21 2 (jm j1 j2)) (q21 (b-2:Nat) sG2j))))))
    (jAdd (jm dR2j uvRj) (jm dC2j Csumj))
  let s_GGrj:=jAdd (jm dG2j (jAdd (q21 2 j1) (jAdd (q21 (a-2:Nat) rG2j) (q21 (b-1:Nat) (jAdd (q21 2 (jm j0 j2)) (q21 (a-2:Nat) sG2j))))))
    (jAdd (jm dR2j Rsumj) (jm dC2j uvCj))
  let s_GGsj:=jAdd (jm dG2j (jAdd (q21 2 j2) (jAdd (q21 2 (jm j0 j1)) (jAdd (q21 (2*(b-2):Nat) (jm j0 j2))
    (jAdd (q21 (2*(a-2):Nat) (jm j1 j2)) (q21 ((a-2)*(b-2):Nat) sG2j))))))
    (jAdd (jm dR2j uvRj) (jm dC2j uvCj))
  let s_RR0j:=jAdd (jm dG2j (q21 (a:Int) Rsumj)) (jAdd (jm dR2j (jAdd one (q21 (b-1:Nat) pR2j))) (jm dC2j (q21 (a:Int) wRC2j)))
  let s_RRpj:=jAdd (jm dG2j (q21 (a:Int) uvRj)) (jAdd (jm dR2j (jAdd (q21 2 j3) (q21 (b-2:Nat) pR2j))) (jm dC2j (q21 (a:Int) wRC2j)))
  let s_CC0j:=jAdd (jm dG2j (q21 (b:Int) Csumj)) (jAdd (jm dR2j (q21 (b:Int) wRC2j)) (jm dC2j (jAdd one (q21 (a-1:Nat) rC2j))))
  let s_CCrj:=jAdd (jm dG2j (q21 (b:Int) uvCj)) (jAdd (jm dR2j (q21 (b:Int) wRC2j)) (jm dC2j (jAdd (q21 2 j4) (q21 (a-2:Nat) rC2j))))
  let s_RGuj:=jAdd (jm dG2j (jAdd j5 (jAdd (q21 (b-1:Nat) (jm j6 j0)) (jAdd (q21 (a-1:Nat) (jm j5 j1))
    (q21 ((a-1)*(b-1):Nat) (jm j6 j2)))))) (jAdd (jm dR2j (jAdd j5 (q21 (b-1:Nat) (jm j3 j6)))) (jm dC2j (jm j9 cCj)))
  let s_RGvj:=jAdd (jm dG2j (jAdd j6 (jAdd (jm j5 j0) (jAdd (q21 (b-2:Nat) (jm j6 j0)) (jAdd (q21 (a-1:Nat) (jm j6 j1))
    (q21 (a-1:Nat) (jAdd (jm j5 j2) (q21 (b-2:Nat) (jm j6 j2)))))))))
    (jAdd (jm dR2j (jAdd j6 (jAdd (jm j3 j5) (q21 (b-2:Nat) (jm j3 j6))))) (jm dC2j (jm j9 cCj)))
  let s_CGuj:=jAdd (jm dG2j (jAdd j7 (jAdd (q21 (a-1:Nat) (jm j8 j1)) (jAdd (q21 (b-1:Nat) (jm j7 j0))
    (q21 ((a-1)*(b-1):Nat) (jm j8 j2)))))) (jAdd (jm dR2j (jm j9 cRj)) (jm dC2j (jAdd j7 (q21 (a-1:Nat) (jm j4 j8)))))
  let s_CGvj:=jAdd (jm dG2j (jAdd j8 (jAdd (jm j7 j1) (jAdd (q21 (a-2:Nat) (jm j8 j1)) (jAdd (q21 (b-1:Nat) (jm j8 j0))
    (q21 (b-1:Nat) (jAdd (jm j7 j2) (q21 (a-2:Nat) (jm j8 j2)))))))))
    (jAdd (jm dR2j (jm j9 cRj)) (jm dC2j (jAdd j8 (jAdd (jm j4 j7) (q21 (a-2:Nat) (jm j4 j8))))))
  let s_RCj:=jAdd (jm dG2j (jm cRj cCj)) (jAdd (jm dR2j (jm j9 (jAdd one (q21 (b-1:Nat) j3)))) (jm dC2j (jm j9 (jAdd one (q21 (a-1:Nat) j4)))))
  let jets:=[
    jAdd (q21 (N:Int) (jSub (q21 2 one) (q21 8 s_GG0j))) (q21 8 (jm KdGj KdGj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j0) (jm (jm j0 j0) j0)) (q21 8 s_GGpj))) (q21 8 (jm KdGj KdGj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j1) (jm (jm j1 j1) j1)) (q21 8 s_GGrj))) (q21 8 (jm KdGj KdGj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j2) (jm (jm j2 j2) j2)) (q21 8 s_GGsj))) (q21 8 (jm KdGj KdGj)),
    jAdd (q21 (N:Int) (jSub (q21 2 one) (q21 8 s_RR0j))) (q21 8 (jm KdRj KdRj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j3) (jm (jm j3 j3) j3)) (q21 8 s_RRpj))) (q21 8 (jm KdRj KdRj)),
    jAdd (q21 (N:Int) (jSub (q21 2 one) (q21 8 s_CC0j))) (q21 8 (jm KdCj KdCj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j4) (jm (jm j4 j4) j4)) (q21 8 s_CCrj))) (q21 8 (jm KdCj KdCj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j5) (jm (jm j5 j5) j5)) (q21 8 s_RGuj))) (q21 8 (jm KdRj KdGj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j6) (jm (jm j6 j6) j6)) (q21 8 s_RGvj))) (q21 8 (jm KdRj KdGj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j7) (jm (jm j7 j7) j7)) (q21 8 s_CGuj))) (q21 8 (jm KdCj KdGj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j8) (jm (jm j8 j8) j8)) (q21 8 s_CGvj))) (q21 8 (jm KdCj KdGj)),
    jAdd (q21 (N:Int) (jSub (jSub (q21 3 j9) (jm (jm j9 j9) j9)) (q21 8 s_RCj))) (q21 8 (jm KdRj KdCj)),
    jSub (jm j10 KsGj) one,jSub (jm j11 KsRj) one,jSub (jm j12 KsCj) one
  ]
  have hjets_eq:(q120 a b S RInt x).1=jets:=rfl
  have hban' : q25 16 S Sc 0 RInt C jets=true:=by simpa only [← hjets_eq] using hban
  have hvalid : ∀ j:Fin 16,q56 S 0 RInt (jets.getD j default) (fun d u=>F d u j):=by
    intro j
    fin_cases j
    · have ht:=q31 (q33 (N:Int) (q32 (q33 2 hvOne) (q33 8
        (q31 (q36 hS hvdG2 (q31 hvOne (q31 (q33 ((b-1:Nat):Int) hvpG2)
          (q31 (q33 ((a-1:Nat):Int) hvrG2) (q33 (((a-1)*(b-1):Nat):Int) hvsG2)))))
          (q31 (q36 hS hvdR2 hvRsum) (q36 hS hvdC2 hvCsum))))))
        (q33 8 (q36 hS hvKdG hvKdG))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf29];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j0 hv0) (q33 8
        (q31 (q36 hS hvdG2 (q31 (q33 2 hv0) (q31 (q33 ((b-2:Nat):Int) hvpG2)
          (q33 ((a-1:Nat):Int) (q31 (q33 2 (q36 hS hv1 hv2)) (q33 ((b-2:Nat):Int) hvsG2))))))
          (q31 (q36 hS hvdR2 hvuvR) (q36 hS hvdC2 hvCsum))))))
        (q33 8 (q36 hS hvKdG hvKdG))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf30];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j1 hv1) (q33 8
        (q31 (q36 hS hvdG2 (q31 (q33 2 hv1) (q31 (q33 ((a-2:Nat):Int) hvrG2)
          (q33 ((b-1:Nat):Int) (q31 (q33 2 (q36 hS hv0 hv2)) (q33 ((a-2:Nat):Int) hvsG2))))))
          (q31 (q36 hS hvdR2 hvRsum) (q36 hS hvdC2 hvuvC))))))
        (q33 8 (q36 hS hvKdG hvKdG))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf31];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j2 hv2) (q33 8
        (q31 (q36 hS hvdG2 (q31 (q33 2 hv2) (q31 (q33 2 (q36 hS hv0 hv1))
          (q31 (q33 ((2*(b-2):Nat):Int) (q36 hS hv0 hv2)) (q31 (q33 ((2*(a-2):Nat):Int) (q36 hS hv1 hv2))
            (q33 (((a-2)*(b-2):Nat):Int) hvsG2))))))
          (q31 (q36 hS hvdR2 hvuvR) (q36 hS hvdC2 hvuvC))))))
        (q33 8 (q36 hS hvKdG hvKdG))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf32];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q33 2 hvOne) (q33 8
        (q31 (q36 hS hvdG2 (q33 (a:Int) hvRsum))
          (q31 (q36 hS hvdR2 (q31 hvOne (q33 ((b-1:Nat):Int) hvpR2)))
            (q36 hS hvdC2 (q33 (a:Int) hvwRC2)))))))
        (q33 8 (q36 hS hvKdR hvKdR))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf33];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j3 hv3) (q33 8
        (q31 (q36 hS hvdG2 (q33 (a:Int) hvuvR))
          (q31 (q36 hS hvdR2 (q31 (q33 2 hv3) (q33 ((b-2:Nat):Int) hvpR2)))
            (q36 hS hvdC2 (q33 (a:Int) hvwRC2)))))))
        (q33 8 (q36 hS hvKdR hvKdR))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf34];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q33 2 hvOne) (q33 8
        (q31 (q36 hS hvdG2 (q33 (b:Int) hvCsum))
          (q31 (q36 hS hvdR2 (q33 (b:Int) hvwRC2))
            (q36 hS hvdC2 (q31 hvOne (q33 ((a-1:Nat):Int) hvrC2))))))))
        (q33 8 (q36 hS hvKdC hvKdC))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf35];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j4 hv4) (q33 8
        (q31 (q36 hS hvdG2 (q33 (b:Int) hvuvC))
          (q31 (q36 hS hvdR2 (q33 (b:Int) hvwRC2))
            (q36 hS hvdC2 (q31 (q33 2 hv4) (q33 ((a-2:Nat):Int) hvrC2))))))))
        (q33 8 (q36 hS hvKdC hvKdC))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf36];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j5 hv5) (q33 8
        (q31 (q36 hS hvdG2 (q31 hv5 (q31 (q33 ((b-1:Nat):Int) (q36 hS hv6 hv0))
          (q31 (q33 ((a-1:Nat):Int) (q36 hS hv5 hv1)) (q33 (((a-1)*(b-1):Nat):Int) (q36 hS hv6 hv2))))))
          (q31 (q36 hS hvdR2 (q31 hv5 (q33 ((b-1:Nat):Int) (q36 hS hv3 hv6))))
            (q36 hS hvdC2 (q36 hS hv9 hvcC)))))))
        (q33 8 (q36 hS hvKdR hvKdG))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf37];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j6 hv6) (q33 8
        (q31 (q36 hS hvdG2 (q31 hv6 (q31 (q36 hS hv5 hv0)
          (q31 (q33 ((b-2:Nat):Int) (q36 hS hv6 hv0)) (q31 (q33 ((a-1:Nat):Int) (q36 hS hv6 hv1))
            (q33 ((a-1:Nat):Int) (q31 (q36 hS hv5 hv2) (q33 ((b-2:Nat):Int) (q36 hS hv6 hv2)))))))))
          (q31 (q36 hS hvdR2 (q31 hv6 (q31 (q36 hS hv3 hv5) (q33 ((b-2:Nat):Int) (q36 hS hv3 hv6)))))
            (q36 hS hvdC2 (q36 hS hv9 hvcC)))))))
        (q33 8 (q36 hS hvKdR hvKdG))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf38];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j7 hv7) (q33 8
        (q31 (q36 hS hvdG2 (q31 hv7 (q31 (q33 ((a-1:Nat):Int) (q36 hS hv8 hv1))
          (q31 (q33 ((b-1:Nat):Int) (q36 hS hv7 hv0)) (q33 (((a-1)*(b-1):Nat):Int) (q36 hS hv8 hv2))))))
          (q31 (q36 hS hvdR2 (q36 hS hv9 hvcR))
            (q36 hS hvdC2 (q31 hv7 (q33 ((a-1:Nat):Int) (q36 hS hv4 hv8)))))))))
        (q33 8 (q36 hS hvKdC hvKdG))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf39];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j8 hv8) (q33 8
        (q31 (q36 hS hvdG2 (q31 hv8 (q31 (q36 hS hv7 hv1)
          (q31 (q33 ((a-2:Nat):Int) (q36 hS hv8 hv1)) (q31 (q33 ((b-1:Nat):Int) (q36 hS hv8 hv0))
            (q33 ((b-1:Nat):Int) (q31 (q36 hS hv7 hv2) (q33 ((a-2:Nat):Int) (q36 hS hv8 hv2)))))))))
          (q31 (q36 hS hvdR2 (q36 hS hv9 hvcR))
            (q36 hS hvdC2 (q31 hv8 (q31 (q36 hS hv4 hv7) (q33 ((a-2:Nat):Int) (q36 hS hv4 hv8))))))))))
        (q33 8 (q36 hS hvKdC hvKdG))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf40];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · have ht:=q31 (q33 (N:Int) (q32 (q48 hS j9 hv9) (q33 8
        (q31 (q36 hS hvdG2 (q36 hS hvcR hvcC))
          (q31 (q36 hS hvdR2 (q36 hS hv9 (q31 hvOne (q33 ((b-1:Nat):Int) hv3))))
            (q36 hS hvdC2 (q36 hS hv9 (q31 hvOne (q33 ((a-1:Nat):Int) hv4)))))))))
        (q33 8 (q36 hS hvKdR hvKdC))
      exact (ht).congr_fn fun d u=>by dsimp only [F,zf41];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    · exact q32 (q36 hS hv10 hvKsG) hvOne
    · exact q32 (q36 hS hv11 hvKsR) hvOne
    · exact q32 (q36 hS hv12 hvKsC) hvOne
  let detK0j:=(q120 a b S RInt x).2.1
  let detKaj:=(q120 a b S RInt x).2.2.1
  let detKbj:=(q120 a b S RInt x).2.2.2.1
  let kDj:=(q120 a b S RInt x).2.2.2.2
  let zf42:=zf16;let zf43:=fun d u=>(a:ℝ)*zf17 d u;let zf44:=fun d u=>(b:ℝ)*zf18 d u
  let zf45:=zf17;let zf46:=fun d u=>1+((b-1:ℕ):ℝ)*zf3 d u;let zf47:=fun d u=>(b:ℝ)*zf9 d u
  let zf48:=zf18;let zf49:=fun d u=>(a:ℝ)*zf9 d u;let zf50:=fun d u=>1+((a-1:ℕ):ℝ)*zf4 d u
  let zf51:=fun d u=>zf42 d u*(zf46 d u*zf50 d u-zf47 d u*zf49 d u) -
    zf43 d u*(zf45 d u*zf50 d u-zf47 d u*zf48 d u) +
    zf44 d u*(zf45 d u*zf49 d u-zf46 d u*zf48 d u)
  let zf52:=fun d u=>(1+((b-1:ℕ):ℝ)*zf0 d u-zf1 d u-((b-1:ℕ):ℝ)*zf2 d u)*(1-zf4 d u) -
    ((b:ℝ)*(zf7 d u-zf8 d u))*(zf7 d u-zf8 d u)
  let zf53:=fun d u=>(1-zf0 d u+((a-1:ℕ):ℝ)*zf1 d u-((a-1:ℕ):ℝ)*zf2 d u)*(1-zf3 d u) -
    ((a:ℝ)*(zf5 d u-zf6 d u))*(zf5 d u-zf6 d u)
  let zf54:=fun d u=>1-zf0 d u-zf1 d u+zf2 d u
  have hvdetK0:q56 S 0 RInt detK0j zf51:=by
    have hvk01:q56 S 0 RInt (q21 (a:Int) cRj) zf43:=by
      exact (q33 _ hvcR).congr_fn fun d u=>by dsimp only [zf43,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    have hvk02:q56 S 0 RInt (q21 (b:Int) cCj) zf44:=by
      exact (q33 _ hvcC).congr_fn fun d u=>by dsimp only [zf44,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    have hvk11:q56 S 0 RInt (jAdd one (q21 (b-1:Nat) j3)) zf46:=by
      exact (q31 hvOne (q33 _ hv3)).congr_fn fun d u=>by dsimp only [zf46,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    have hvk12:q56 S 0 RInt (q21 (b:Int) j9) zf47:=by
      exact (q33 _ hv9).congr_fn fun d u=>by dsimp only [zf47,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    have hvk21:q56 S 0 RInt (q21 (a:Int) j9) zf49:=by
      exact (q33 _ hv9).congr_fn fun d u=>by dsimp only [zf49,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    have hvk22:q56 S 0 RInt (jAdd one (q21 (a-1:Nat) j4)) zf50:=by
      exact (q31 hvOne (q33 _ hv4)).congr_fn fun d u=>by dsimp only [zf50,zf0,zf1,zf2,zf3,zf4,zf5,zf6,zf7,zf8,zf9,zf10,zf11,zf12,zf13,zf14,zf15];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
    exact q31
      (q32 (q36 hS hvcG (q32 (q36 hS hvk11 hvk22) (q36 hS hvk12 hvk21)))
        (q36 hS hvk01 (q32 (q36 hS hvcR hvk22) (q36 hS hvk12 hvcC))))
      (q36 hS hvk02 (q32 (q36 hS hvcR hvk21) (q36 hS hvk11 hvcC)))
  have hvdetKa:q56 S 0 RInt detKaj zf52:=by
    have hvka00:=q32 (q32 (q31 hvOne (q33 (b-1:Nat) hv0)) hv1) (q33 (b-1:Nat) hv2)
    have hvsCG:=q32 hv7 hv8
    have ht:=q32 (q36 hS hvka00 (q32 hvOne hv4)) (q36 hS (q33 (b:Int) hvsCG) hvsCG)
    exact (ht).congr_fn fun d u=>by dsimp only [zf52,zf0,zf1,zf2,zf4,zf7,zf8];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvdetKb:q56 S 0 RInt detKbj zf53:=by
    have hvkb00:=q32 (q31 (q32 hvOne hv0) (q33 (a-1:Nat) hv1)) (q33 (a-1:Nat) hv2)
    have hvsRG:=q32 hv5 hv6
    have ht:=q32 (q36 hS hvkb00 (q32 hvOne hv3)) (q36 hS (q33 (a:Int) hvsRG) hvsRG)
    exact (ht).congr_fn fun d u=>by dsimp only [zf53,zf0,zf1,zf2,zf3,zf5,zf6];(try simp only [Int.cast_natCast,Int.cast_ofNat,Int.ofNat_eq_natCast]);try ring
  have hvkD:q56 S 0 RInt kDj zf54 :=
    q31 (q32 (q32 hvOne hv0) hv1) hv2
  obtain ⟨u,hu,huF⟩:=q40 S Sc 0 RInt C jets F hban' hvalid 0 (by simp)
  clear hvalid jets hjets_eq hban' hvOne hvcG hvcR hvcC hvKdG hvKdR hvKdC hvKsG hvKsR hvKsC
    hvdG2 hvdR2 hvdC2 hvpG2 hvrG2 hvsG2 hvpR2 hvrC2 hvuRG2 hvvRG2 hvuCG2 hvvCG2 hvwRC2
    hvRsum hvCsum hvuvR hvuvC cGj cRj cCj KdGj KdRj KdCj KsGj KsRj KsCj
    dG2j dR2j dC2j pG2j rG2j sG2j pR2j rC2j uRG2j vRG2j uCG2j vCG2j wRC2j Rsumj Csumj uvRj uvCj one jm
    s_GG0j s_GGpj s_GGrj s_GGsj s_RR0j s_RRpj s_CC0j s_CCrj s_RGuj s_RGvj s_CGuj s_CGvj s_RCj hban
  have h0δ : |(0:ℝ)| ≤ ((0:Nat):ℝ)/(S:ℝ):=by simp
  have bpG:=q47 hS hv0 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j0,jVar];omega) h0δ hu
  have brG:=q47 hS hv1 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j1,jVar];omega) h0δ hu
  have bsG:=q47 hS hv2 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j2,jVar];omega) h0δ hu
  have bpR:=q47 hS hv3 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j3,jVar];omega) h0δ hu
  have brC:=q47 hS hv4 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j4,jVar];omega) h0δ hu
  have buRG:=q47 hS hv5 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j5,jVar];omega) h0δ hu
  have bvRG:=q47 hS hv6 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j6,jVar];omega) h0δ hu
  have buCG:=q47 hS hv7 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j7,jVar];omega) h0δ hu
  have bvCG:=q47 hS hv8 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j8,jVar];omega) h0δ hu
  have bwRC:=q47 hS hv9 (by simp only [Bool.and_eq_true,decide_eq_true_eq,q53 hS];dsimp only [j9,jVar];omega) h0δ hu
  have pdG:=q45 hS hv10 (by rw [decide_eq_true_eq,q53 hS];dsimp [j10,jVar];omega) h0δ hu
  have pdR:=q45 hS hv11 (by rw [decide_eq_true_eq,q53 hS];dsimp [j11,jVar];omega) h0δ hu
  have pdC:=q45 hS hv12 (by rw [decide_eq_true_eq,q53 hS];dsimp [j12,jVar];omega) h0δ hu
  have psGk:=q45 hS hv13 (by rw [decide_eq_true_eq,q53 hS];dsimp [j13,jVar];omega) h0δ hu
  have psRk:=q45 hS hv14 (by rw [decide_eq_true_eq,q53 hS];dsimp [j14,jVar];omega) h0δ hu
  have psCk:=q45 hS hv15 (by rw [decide_eq_true_eq,q53 hS];dsimp [j15,jVar];omega) h0δ hu
  have huvR:=sub_ne_zero.mp (q44 hS (q32 hv5 hv6) (by rw [decide_eq_true_eq,q54 hS];dsimp [j5,j6,jSub,jVar];exact hg56) h0δ hu)
  have huvC:=sub_ne_zero.mp (q44 hS (q32 hv7 hv8) (by rw [decide_eq_true_eq,q54 hS];dsimp [j7,j8,jSub,jVar];exact hg78) h0δ hu)
  have hpvR:=sub_ne_zero.mp (q44 hS (q32 hv0 hv6) (by rw [decide_eq_true_eq,q54 hS];dsimp [j0,j6,jSub,jVar];exact hg06) h0δ hu)
  have hrvC:=sub_ne_zero.mp (q44 hS (q32 hv1 hv8) (by rw [decide_eq_true_eq,q54 hS];dsimp [j1,j8,jSub,jVar];exact hg18) h0δ hu)
  have huRvC:=sub_ne_zero.mp (q44 hS (q32 hv5 hv8) (by rw [decide_eq_true_eq,q54 hS];dsimp [j5,j8,jSub,jVar];exact hg58) h0δ hu)
  have hdetK0_ne:=q44 hS hvdetK0 (decide_eq_true_eq.mpr hdK0) h0δ hu
  have hdetKa_ne:=q44 hS hvdetKa (decide_eq_true_eq.mpr hdKa) h0δ hu
  have hdetKb_ne:=q44 hS hvdetKb (decide_eq_true_eq.mpr hdKb) h0δ hu
  have hkD_ne:=q44 hS hvkD (decide_eq_true_eq.mpr hdkD) h0δ hu
  clear hvdetK0 hvdetKa hvdetKb hvkD detK0j detKaj detKbj kDj
    hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15
    j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  have hf : ∀ j:Fin 16,F 0 u j=0:=fun j=>congr_fun huF j
  refine q119 a b (by omega) (by omega)
    (zf0 0 u) (zf1 0 u) (zf2 0 u) (zf3 0 u) (zf4 0 u)
    (zf5 0 u) (zf6 0 u) (zf7 0 u) (zf8 0 u) (zf9 0 u)
    (zf10 0 u) (zf11 0 u) (zf12 0 u) (zf13 0 u) (zf14 0 u) (zf15 0 u)
    bpG brG bsG bpR brC buRG bvRG buCG bvCG bwRC pdG pdR pdC psGk psRk psCk
    huvR huvC hpvR hrvC huRvC
    hdetK0_ne hdetKa_ne hdetKb_ne hkD_ne ?_
  dsimp only [q115]
  refine ⟨
    (by have h:=hf ⟨0,by decide⟩;dsimp only [F,zf29,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨1,by decide⟩;dsimp only [F,zf30,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨2,by decide⟩;dsimp only [F,zf31,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨3,by decide⟩;dsimp only [F,zf32,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨4,by decide⟩;dsimp only [F,zf33,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨5,by decide⟩;dsimp only [F,zf34,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨6,by decide⟩;dsimp only [F,zf35,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨7,by decide⟩;dsimp only [F,zf36,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨8,by decide⟩;dsimp only [F,zf37,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨9,by decide⟩;dsimp only [F,zf38,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨10,by decide⟩;dsimp only [F,zf39,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨11,by decide⟩;dsimp only [F,zf40,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨12,by decide⟩;dsimp only [F,zf41,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨13,by decide⟩;dsimp only [F,zf22,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨14,by decide⟩;dsimp only [F,zf23,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h),
    (by have h:=hf ⟨15,by decide⟩;dsimp only [F,zf24,zf16,zf17,zf18,zf19,zf20,zf21,zf25,zf26,zf27,zf28] at h;exact h)⟩
end FamilyRookMinus1
section FamilyCirculant
def q123 (N d:ℕ):ℕ:=min (d % N) (N-d % N)
lemma q124 (N d:ℕ) (hN:0 < N):q123 N d ≤ N/2:=by
  have hm:d % N < N:=Nat.mod_lt d hN
  dsimp [q123];omega
lemma q125 (N:ℕ):q123 N 0=0:=by
  simp [q123]
lemma q126 (N d:ℕ) (hN:0 < N):q123 N d=0 ↔ d % N=0:=by
  have hm:d % N < N:=Nat.mod_lt d hN
  dsimp [q123];omega
lemma q127 (N d k:ℕ):q123 N (d+k*N)=q123 N d:=by
  simp [q123,Nat.add_mul_mod_self_right]
lemma q128 (N d:ℕ) (hN:0 < N):q123 N (N-d % N)=q123 N d:=by
  have hm:d % N < N:=Nat.mod_lt d hN
  dsimp [q123]
  by_cases h0:d % N=0
  · simp [h0,Nat.mod_self]
  · have hlt:N-d % N < N:=by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
lemma q129 (N i j:ℕ) (hi:i < N) (hj:j < N) :
    q123 N (i+N-j)=q123 N (j+N-i):=by
  dsimp [q123]
  by_cases heq:i=j
  · subst heq;simp [Nat.mod_self]
  · by_cases hij:i < j
    · have h1:i+N-j < N:=by omega
      have h2:(j+N-i) % N=j-i:=by
        rw [show j+N-i=(j-i)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1,h2];omega
    · have h1:j+N-i < N:=by omega
      have h2:(i+N-j) % N=i-j:=by
        rw [show i+N-j=(i-j)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1,h2];omega
lemma q130 (N i j:ℕ) (hi:i < N) (hj:j < N) :
    q123 N (i+N-j)=min (if j ≤ i then i-j else i+N-j) (N-(if j ≤ i then i-j else i+N-j)):=by
  dsimp [q123]
  split_ifs with h
  · have hlt:i-j < N:=by omega
    have hm:(i+N-j) % N=i-j:=by
      rw [show i+N-j=(i-j)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hlt]
    rw [hm]
  · have hlt:i+N-j < N:=by omega
    rw [Nat.mod_eq_of_lt hlt]
def q131 (N:ℕ) (a:ℕ→ℝ):Matrix (Fin N) (Fin N) ℝ :=
  fun i j=>a (q123 N (i.1+N-j.1))
lemma q132 (N:ℕ) (a:ℕ→ℝ) (i j:Fin N) :
    q131 N a i j=q131 N a j i:=by
  dsimp [q131];rw [q129 N i.1 j.1 i.2 j.2]
lemma q133 (N:ℕ) (a:ℕ→ℝ) (ha0:a 0=1) (i:Fin N) :
    q131 N a i i=1:=by
  dsimp [q131]
  have h0:q123 N (i.1+N-i.1)=0:=by
    rw [show i.1+N-i.1=N by omega,q123,Nat.mod_self];simp
  rw [h0,ha0]
lemma q134 (N:ℕ) (a:ℕ→ℝ)
    (hoff : ∀ d,1 ≤ d→d ≤ N/2→1 < a d∧a d < 2)
    (i j:Fin N) (hij:i ≠ j) :
    1 < q131 N a i j∧q131 N a i j < 2:=by
  have hN:0 < N:=Fin.pos i
  have hne:i.1 ≠ j.1:=fun h=>hij (Fin.ext h)
  have hd_pos:1 ≤ q123 N (i.1+N-j.1):=by
    by_contra h0
    have hz:q123 N (i.1+N-j.1)=0:=by omega
    rw [q126 N (i.1+N-j.1) hN] at hz
    have hmod:(i.1+N-j.1) % N=if j.1 ≤ i.1 then i.1-j.1 else i.1+N-j.1:=by
      split_ifs with h
      · rw [show i.1+N-j.1=(i.1-j.1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hz;split_ifs at hz <;> omega
  exact hoff _ hd_pos (q124 N _ hN)
lemma q135 (N a b:ℕ) (hN:3 ≤ N) (ha:a < N) (hb:b < N) :
    q123 N (a+N-b) ≤ 1 ↔ a=b∨(a+1) % N=b∨(b+1) % N=a:=by
  dsimp [q123]
  have hmod:(a+N-b) % N=if b ≤ a then a-b else a+N-b:=by
    split_ifs with h
    · rw [show a+N-b=(a-b)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  by_cases ha1:a+1 < N <;> by_cases hb1:b+1 < N <;> split_ifs with h
  · rw [Nat.mod_eq_of_lt ha1,Nat.mod_eq_of_lt hb1];omega
  · rw [Nat.mod_eq_of_lt ha1,Nat.mod_eq_of_lt hb1];omega
  · rw [Nat.mod_eq_of_lt ha1,show b+1=N by omega,Nat.mod_self];omega
  · rw [Nat.mod_eq_of_lt ha1,show b+1=N by omega,Nat.mod_self];omega
  · rw [show a+1=N by omega,Nat.mod_self,Nat.mod_eq_of_lt hb1];omega
  · rw [show a+1=N by omega,Nat.mod_self,Nat.mod_eq_of_lt hb1];omega
  · rw [show a+1=N by omega,show b+1=N by omega,Nat.mod_self];omega
  · rw [show a+1=N by omega,show b+1=N by omega,Nat.mod_self];omega
lemma q136 (N:ℕ) (hN:5 ≤ N) (a:ℕ→ℝ)
    (hinc : ∀ x y,x < y→y ≤ N/2→a x < a y) :
    ∀ i j:Fin N,i ≠ j→∃ k:Fin N,k ≠ i∧k ≠ j∧q131 N a i k ≠ q131 N a j k:=by
  intro i j hij
  have hne:i.1 ≠ j.1:=fun h=>hij (Fin.ext h)
  let k1:Fin N:=⟨(i.1+1) % N,Nat.mod_lt _ (by omega)⟩
  let k2:Fin N:=⟨(i.1+N-1) % N,Nat.mod_lt _ (by omega)⟩
  have hk1_val:k1.1=if i.1+1 < N then i.1+1 else 0:=by
    dsimp [k1];split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show i.1+1=N by omega,Nat.mod_self]
  have hk2_val:k2.1=if i.1=0 then N-1 else i.1-1:=by
    dsimp [k2];split_ifs with h
    · rw [h,zero_add,Nat.mod_eq_of_lt (by omega)]
    · rw [show i.1+N-1=(i.1-1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have hk1_i:k1 ≠ i:=fun h=>by
    have hv:=congrArg Fin.val h;rw [hk1_val] at hv;split_ifs at hv <;> omega
  have hk2_i:k2 ≠ i:=fun h=>by
    have hv:=congrArg Fin.val h;rw [hk2_val] at hv;split_ifs at hv <;> omega
  have hk1_d:q123 N (i.1+N-k1.1)=1:=by
    rw [q130 N i.1 k1.1 i.2 k1.2,hk1_val];split_ifs <;> omega
  have hk2_d:q123 N (i.1+N-k2.1)=1:=by
    rw [q130 N i.1 k2.1 i.2 k2.2,hk2_val];split_ifs <;> omega
  have hk1p:(k1.1+1) % N=if i.1+2 < N then i.1+2 else i.1+2-N:=by
    rw [hk1_val];split_ifs with h1 h2 h2
    · exact Nat.mod_eq_of_lt h2
    · have:i.1+2=N:=by omega
      rw [this,Nat.mod_self];omega
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)];omega
  have hk2p:(k2.1+1) % N=i.1:=by
    rw [hk2_val];split_ifs with h
    · rw [show N-1+1=N by omega,Nat.mod_self];omega
    · rw [show i.1-1+1=i.1 by omega,Nat.mod_eq_of_lt i.2]
  by_cases h1:k1 ≠ j∧1 < q123 N (j.1+N-k1.1)
  · refine ⟨k1,hk1_i,h1.1,?_⟩
    dsimp [q131];rw [hk1_d]
    exact ne_of_lt (hinc 1 _ h1.2 (q124 N _ (by omega)))
  · have hle:k1=j∨q123 N (j.1+N-k1.1) ≤ 1:=by
      by_cases hkj:k1=j
      · exact Or.inl hkj
      · refine Or.inr ?_;by_contra hgt;exact h1 ⟨hkj,by omega⟩
    have hcase:j.1=k1.1∨j.1=(k1.1+1) % N:=by
      rcases hle with hkj | hle1
      · left;exact congrArg Fin.val hkj.symm
      · rw [q135 N j.1 k1.1 (by omega) j.2 k1.2] at hle1
        rcases hle1 with hjk | hjk | hkj
        · left;exact hjk
        · have hj_val:j.1=i.1:=by
            by_cases hjN:j.1+1 < N <;> by_cases hkN:k1.1+1 < N
            · rw [Nat.mod_eq_of_lt hjN,hk1_val] at hjk;split_ifs at hjk <;> omega
            · rw [Nat.mod_eq_of_lt hjN,hk1_val] at hjk;split_ifs at hjk <;> omega
            · rw [show j.1+1=N by omega,Nat.mod_self,hk1_val] at hjk;split_ifs at hjk <;> omega
            · rw [show j.1+1=N by omega,Nat.mod_self,hk1_val] at hjk;split_ifs at hjk <;> omega
          exact absurd hj_val hne.symm
        · right;exact hkj.symm
    have hk2_j:k2 ≠ j:=fun h=>by
      have hiN:i.1 < N:=i.2
      have hv:=congrArg Fin.val h;rw [← hv] at hcase
      rw [hk1p,hk1_val,hk2_val] at hcase
      rcases hcase with hc | hc <;> split_ifs at hc <;> omega
    have hk2_lt:1 < q123 N (j.1+N-k2.1):=by
      by_contra hle2
      have hle1:q123 N (j.1+N-k2.1) ≤ 1:=by omega
      rw [q135 N j.1 k2.1 (by omega) j.2 k2.2] at hle1
      rcases hle1 with hjk | h1m | h2m
      · exact hk2_j (Fin.ext hjk.symm)
      · have hiN:i.1 < N:=i.2;have hjN2:j.1 < N:=j.2
        rw [hk1p,hk1_val] at hcase
        by_cases hjN:j.1+1 < N
        · rw [Nat.mod_eq_of_lt hjN,hk2_val] at h1m
          rcases hcase with hc | hc <;> split_ifs at hc h1m <;> omega
        · rw [show j.1+1=N by omega,Nat.mod_self,hk2_val] at h1m
          rcases hcase with hc | hc <;> split_ifs at hc h1m <;> omega
      · have hiN:i.1 < N:=i.2
        rw [hk2p] at h2m
        rw [hk1p,hk1_val] at hcase
        rcases hcase with hc | hc <;> split_ifs at hc <;> omega
    refine ⟨k2,hk2_i,hk2_j,?_⟩
    dsimp [q131];rw [hk2_d]
    exact ne_of_lt (hinc 1 _ hk2_lt (q124 N _ (by omega)))
lemma q137 (N:ℕ) (hN:5 ≤ N) (a:ℕ→ℝ)
    (hpos : ∀ d,d ≤ N/2→0 < a d)
    (hconc : ∀ d,1 ≤ d→d ≤ N/2 →
      a (q123 N (d+N-1))-2*a (q123 N d)+a (q123 N (d+1)) < 0)
    (v:Fin N→ℝ) (hv:(q131 N a).mulVec v=0):v=0:=by
  have hNpos:0 < N:=by omega
  have hNR:(0:ℝ) < (N:ℝ):=Nat.cast_pos.mpr hNpos
  have hNC:(N:ℂ) ≠ 0:=Nat.cast_ne_zero.mpr hNpos.ne'
  let aFull:ℕ→ℝ:=fun k=>a (q123 N k)
  let ω : Fin N→ℂ:=fun r=>Complex.exp (2*Real.pi*Complex.I*(r.1:ℂ)/(N:ℂ))
  have hω_pow_N : ∀ r:Fin N,ω r ^ N=1:=by
    intro r
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hEq:(N:ℂ)*(2*Real.pi*Complex.I*(r.1:ℂ)/(N:ℂ))=(r.1:ℂ)*(2*Real.pi*Complex.I):=by
      field_simp [hNC]
    rw [hEq,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
  have hω_add : ∀ r:Fin N,∀ x y:ℕ,ω r ^ ((x+y) % N)=ω r ^ x*ω r ^ y:=by
    intro r x y
    have hdiv:=Nat.div_add_mod (x+y) N
    conv_rhs=>rw [← pow_add,← hdiv,pow_add,pow_mul,hω_pow_N r,one_pow,one_mul]
  let lamR:Fin N→ℂ:=fun r=>∑ d:Fin N,(aFull d.1:ℂ)*ω r ^ d.1
  have hDFT_eq : ∀ r:Fin N,lamR r*(∑ j:Fin N,(v j:ℂ)*ω r ^ j.1)=0:=by
    intro r
    have hsum0 : ∑ i:Fin N,((q131 N a).mulVec v i:ℂ)*ω r ^ i.1=0:=by
      refine Finset.sum_eq_zero fun i _=>?_
      rw [congr_fun hv i,Pi.zero_apply,Complex.ofReal_zero,zero_mul]
    have hconv : ∑ i:Fin N,((q131 N a).mulVec v i:ℂ)*ω r ^ i.1 =
        lamR r*(∑ j:Fin N,(v j:ℂ)*ω r ^ j.1):=by
      simp_rw [Matrix.mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        ∑ j:Fin N,∑ i:Fin N,(q131 N a i j:ℂ)*(v j:ℂ)*ω r ^ i.1
          = ∑ j:Fin N,(v j:ℂ)*ω r ^ j.1 *
              ∑ i:Fin N,(aFull (i.1+N-j.1):ℂ)*ω r ^ ((i.1+N-j.1) % N):=by
              refine Finset.sum_congr rfl fun j _=>?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _=>?_
              have hmod:(j.1+(i.1+N-j.1)) % N=i.1:=by
                by_cases hji:j.1 ≤ i.1
                · rw [show j.1+(i.1+N-j.1)=i.1+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.2]
                · rw [show j.1+(i.1+N-j.1)=i.1+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.2]
              have hpow : ω r ^ j.1*ω r ^ ((i.1+N-j.1) % N)=ω r ^ i.1:=by
                have hd1:=hω_add r j.1 (i.1+N-j.1)
                have hrem:(i.1+N-j.1) % N < N:=Nat.mod_lt _ hNpos
                have hm2:=hω_add r j.1 ((i.1+N-j.1) % N)
                rw [Nat.add_mod_mod] at hm2
                rw [← hm2,hmod]
              calc
                (q131 N a i j:ℂ)*(v j:ℂ)*ω r ^ i.1
                  = (aFull (i.1+N-j.1):ℂ)*(v j:ℂ)*(ω r ^ j.1*ω r ^ ((i.1+N-j.1) % N)):=by
                      rw [hpow];rfl
                _=(v j:ℂ)*ω r ^ j.1*((aFull (i.1+N-j.1):ℂ)*ω r ^ ((i.1+N-j.1) % N)):=by ring
        _=∑ j:Fin N,(v j:ℂ)*ω r ^ j.1*lamR r:=by
              refine Finset.sum_congr rfl fun j _=>?_
              congr 1
              let fshift:Fin N→Fin N:=fun i=>⟨(i.1+N-j.1) % N,Nat.mod_lt _ hNpos⟩
              have hbij:Function.Bijective fshift:=by
                refine ⟨fun i1 i2 h=>?_,fun d=>?_⟩
                · have hv1:=congrArg Fin.val h;dsimp [fshift] at hv1
                  apply Fin.ext
                  have hlt1:i1.1 < N:=i1.2;have hlt2:i2.1 < N:=i2.2;have hltj:j.1 < N:=j.2
                  by_cases c1:j.1 ≤ i1.1 <;> by_cases c2:j.1 ≤ i2.1
                  · rw [show i1.1+N-j.1=(i1.1-j.1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),
                        show i2.1+N-j.1=(i2.1-j.1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)] at hv1
                    omega
                  · rw [show i1.1+N-j.1=(i1.1-j.1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega)] at hv1
                    omega
                  · rw [Nat.mod_eq_of_lt (by omega),
                        show i2.1+N-j.1=(i2.1-j.1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)] at hv1
                    omega
                  · rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hv1
                    omega
                · refine ⟨⟨(j.1+d.1) % N,Nat.mod_lt _ hNpos⟩,Fin.ext ?_⟩
                  dsimp [fshift]
                  by_cases hjd:j.1+d.1 < N
                  · rw [Nat.mod_eq_of_lt hjd,show j.1+d.1+N-j.1=d.1+1*N by omega,
                      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt d.2]
                  · have hjdl:j.1+d.1-N < j.1:=by omega
                    rw [show j.1+d.1=(j.1+d.1-N)+1*N by omega,Nat.add_mul_mod_self_right,
                      Nat.mod_eq_of_lt (lt_trans hjdl j.2),show j.1+d.1-N+N-j.1=d.1 by omega,Nat.mod_eq_of_lt d.2]
              rw [Fintype.sum_bijective fshift hbij _ (fun d=>(aFull d.1:ℂ)*ω r ^ d.1) (fun i=>by
                dsimp [fshift,aFull];rw [show q123 N ((i.1+N-j.1) % N)=q123 N (i.1+N-j.1) by simp [q123]])]
        _=lamR r*∑ j:Fin N,(v j:ℂ)*ω r ^ j.1:=by
              rw [← Finset.sum_mul,mul_comm]
    rw [← hconv];exact hsum0
  have hlam_ne : ∀ r:Fin N,lamR r ≠ 0:=by
    intro r
    intro hz
    have hre:(lamR r).re=0:=by rw [hz];rfl
    let θ : ℝ:=2*Real.pi*(r.1:ℝ)/(N:ℝ)
    have hω_pow_re : ∀ k:ℕ,(ω r ^ k).re=Real.cos ((k:ℝ)*θ):=by
      intro k
      dsimp [ω,θ]
      rw [← Complex.exp_nat_mul]
      have hEq:(k:ℂ)*(2*Real.pi*Complex.I*(r.1:ℂ)/(N:ℂ)) =
          (((k:ℝ)*(2*Real.pi*(r.1:ℝ)/(N:ℝ)):ℝ):ℂ)*Complex.I:=by
        simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat]
        rw [mul_div_assoc',mul_div_assoc'];ring
      rw [hEq,Complex.exp_ofReal_mul_I_re]
    have hlam_re_eq:(lamR r).re=∑ d:Fin N,aFull d.1*Real.cos ((d.1:ℝ)*θ):=by
      simp only [lamR,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,hω_pow_re]
    by_cases hr0:r.1=0
    · have hθ0 : θ=0:=by dsimp [θ];rw [hr0];simp
      rw [hθ0] at hlam_re_eq
      simp only [mul_zero,Real.cos_zero,mul_one] at hlam_re_eq
      have hpos_sum:0 < ∑ d:Fin N,aFull d.1 :=
        Finset.sum_pos (fun d _=>hpos _ (q124 N d.1 hNpos)) ⟨⟨0,hNpos⟩,Finset.mem_univ _⟩
      linarith
    · have hr_ge1:(1:ℝ) ≤ (r.1:ℝ):=by exact_mod_cast (Nat.pos_of_ne_zero hr0)
      have hr_le:(r.1:ℝ) ≤ (N:ℝ)-1:=by
        have h' : (r.1:ℝ)+1 ≤ (N:ℝ):=by exact_mod_cast r.2
        linarith
      have hθ_pos:0 < θ:=by dsimp [θ];positivity
      have hθ_lt : θ < 2*Real.pi:=by
        dsimp [θ];rw [div_lt_iff₀ hNR]
        nlinarith [Real.two_pi_pos,hr_le]
      have hcos_lt:Real.cos θ < 1:=by
        by_contra hge
        have hle:=Real.cos_le_one θ
        have heq1:Real.cos θ=1:=le_antisymm hle (not_lt.mp hge)
        rw [Real.cos_eq_one_iff] at heq1
        rcases heq1 with ⟨k,hk⟩
        have h0k:(0:ℝ) < k*(2*Real.pi):=by linarith
        have hkpos:(0:ℤ) < k:=by rw [← Int.cast_pos (R:=ℝ)];nlinarith [Real.two_pi_pos]
        have hkge:(1:ℝ) ≤ (k:ℝ):=by exact_mod_cast hkpos
        nlinarith [Real.two_pi_pos]
      have hmul0:2*(Real.cos θ - 1)*(lamR r).re=0:=by rw [hre,mul_zero]
      have hcosN : ∀ k:ℕ,Real.cos ((k+N:ℕ)*θ)=Real.cos ((k:ℝ)*θ):=by
        intro k
        have heq:((k+N:ℕ):ℝ)*θ=(k:ℝ)*θ+(r.1:ℕ)*(2*Real.pi):=by
          dsimp [θ];push_cast;field_simp [hNR.ne'];try ring
        rw [heq,Real.cos_add_nat_mul_two_pi]
      let Δ2:ℕ→ℝ:=fun d=>aFull (d+N-1)-2*aFull d+aFull (d+1)
      have htrig : ∀ d:Fin N,
          2*(Real.cos θ - 1)*Real.cos ((d.1:ℝ)*θ) =
            Real.cos (((d.1+1:ℕ):ℝ)*θ)-2*Real.cos ((d.1:ℝ)*θ) +
            Real.cos (((d.1+N-1:ℕ):ℝ)*θ):=by
        intro d
        have hc1:Real.cos (((d.1+1:ℕ):ℝ)*θ)=Real.cos ((d.1:ℝ)*θ+θ):=by
          congr 1;push_cast;ring
        have hc2:Real.cos (((d.1+N-1:ℕ):ℝ)*θ)=Real.cos ((d.1:ℝ)*θ - θ):=by
          by_cases hd0:d.1=0
          · rw [hd0];simp only [zero_add,Nat.cast_zero,zero_mul,zero_sub,Real.cos_neg]
            have:Real.cos (((N-1:ℕ):ℝ)*θ)=Real.cos (-θ+(r.1:ℕ)*(2*Real.pi)):=by
              congr 1;rw [Nat.cast_sub (by omega:1 ≤ N),Nat.cast_one];dsimp [θ];field_simp [hNR.ne'];ring
            rw [this,Real.cos_add_nat_mul_two_pi,Real.cos_neg]
          · have:((d.1+N-1:ℕ):ℝ)*θ=((d.1:ℝ)*θ - θ)+(r.1:ℕ)*(2*Real.pi):=by
              rw [Nat.cast_sub (by omega:1 ≤ d.1+N),Nat.cast_add,Nat.cast_one];dsimp [θ]
              field_simp [hNR.ne'];ring
            rw [this,Real.cos_add_nat_mul_two_pi]
        rw [hc1,hc2,Real.cos_add,Real.cos_sub];ring
      have hshift_sum : ∀ g:ℕ→ℝ,(∀ k,g (k+N)=g k) →
          (∑ d:Fin N,g ((d.1+1) % N)=∑ d:Fin N,g d.1) ∧
          (∑ d:Fin N,g ((d.1+N-1) % N)=∑ d:Fin N,g d.1):=by
        intro g hg
        let f1:Fin N→Fin N:=fun d=>⟨(d.1+1) % N,Nat.mod_lt _ hNpos⟩
        let f2:Fin N→Fin N:=fun d=>⟨(d.1+N-1) % N,Nat.mod_lt _ hNpos⟩
        have hf1:Function.Bijective f1:=by
          refine ⟨fun a b h=>Fin.ext ?_,fun y=>?_⟩
          · have hv1:=congrArg Fin.val h;dsimp [f1] at hv1
            by_cases ha:a.1+1 < N <;> by_cases hb:b.1+1 < N
            · rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hv1;omega
            · rw [Nat.mod_eq_of_lt ha,show b.1+1=N by omega,Nat.mod_self] at hv1;omega
            · rw [show a.1+1=N by omega,Nat.mod_self,Nat.mod_eq_of_lt hb] at hv1;omega
            · omega
          · refine ⟨⟨(y.1+N-1) % N,Nat.mod_lt _ hNpos⟩,Fin.ext ?_⟩
            dsimp [f1]
            have hylt:y.1 < N:=y.2
            by_cases hy0:y.1=0
            · have hlt:N-1 < N:=by omega
              rw [hy0,zero_add,Nat.mod_eq_of_lt hlt,show N-1+1=N by omega,Nat.mod_self]
            · have hlt:y.1-1 < N:=by omega
              rw [show y.1+N-1=(y.1-1)+1*N by omega,Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt hlt,show y.1-1+1=y.1 by omega,Nat.mod_eq_of_lt hylt]
        have hf2:Function.Bijective f2:=by
          refine ⟨fun a b h=>Fin.ext ?_,fun y=>?_⟩
          · have hv1:=congrArg Fin.val h;dsimp [f2] at hv1
            by_cases ha:0 < a.1 <;> by_cases hb:0 < b.1
            · rw [show a.1+N-1=(a.1-1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),
                  show b.1+N-1=(b.1-1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)] at hv1;omega
            · rw [show a.1+N-1=(a.1-1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega),
                  show b.1=0 by omega,zero_add,Nat.mod_eq_of_lt (by omega)] at hv1;omega
            · rw [show a.1=0 by omega,zero_add,Nat.mod_eq_of_lt (by omega),
                  show b.1+N-1=(b.1-1)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)] at hv1;omega
            · omega
          · refine ⟨⟨(y.1+1) % N,Nat.mod_lt _ hNpos⟩,Fin.ext ?_⟩
            dsimp [f2]
            by_cases hyN:y.1+1=N
            · have hlt:N-1 < N:=by omega
              rw [hyN,Nat.mod_self,zero_add,Nat.mod_eq_of_lt hlt];omega
            · have hylt:y.1 < N:=y.2
              have hlt1:y.1+1 < N:=by omega
              rw [Nat.mod_eq_of_lt hlt1,show y.1+1+N-1=y.1+1*N by omega,
                Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hylt]
        exact ⟨Fintype.sum_bijective f1 hf1 _ (fun d=>g d.1) (fun d=>rfl),
               Fintype.sum_bijective f2 hf2 _ (fun d=>g d.1) (fun d=>rfl)⟩
      have ha_per : ∀ k,aFull (k+N)=aFull k:=fun k=>by
        dsimp [aFull];rw [show k+N=k+1*N by omega,q127]
      have hc_per : ∀ k,Real.cos (((k+N:ℕ):ℝ)*θ)=Real.cos ((k:ℝ)*θ):=hcosN
      have hsum_Δ2 : ∑ d:Fin N,Δ2 d.1=0:=by
        dsimp [Δ2]
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
        have hs1:=(hshift_sum aFull ha_per).1
        have hs2:=(hshift_sum aFull ha_per).2
        have eq1 : ∑ d:Fin N,aFull (d.1+1)=∑ d:Fin N,aFull ((d.1+1) % N) :=
          Finset.sum_congr rfl fun d _=>by dsimp [aFull,q123];simp
        have eq2 : ∑ d:Fin N,aFull (d.1+N-1)=∑ d:Fin N,aFull ((d.1+N-1) % N) :=
          Finset.sum_congr rfl fun d _=>by dsimp [aFull,q123];simp
        rw [eq1,hs1,eq2,hs2,← Finset.mul_sum];ring
      have hbyparts:2*(Real.cos θ - 1)*(lamR r).re =
          ∑ d:Fin N,Δ2 d.1*(Real.cos ((d.1:ℝ)*θ)-1):=by
        rw [hlam_re_eq,Finset.mul_sum]
        have lhs_eq : ∑ d:Fin N,2*(Real.cos θ - 1)*(aFull d.1*Real.cos ((d.1:ℝ)*θ)) =
            ∑ d:Fin N,aFull d.1*(Real.cos (((d.1+1:ℕ):ℝ)*θ)-2*Real.cos ((d.1:ℝ)*θ) +
              Real.cos (((d.1+N-1:ℕ):ℝ)*θ)):=by
          refine Finset.sum_congr rfl fun d _=>?_
          rw [show 2*(Real.cos θ - 1)*(aFull d.1*Real.cos ((d.1:ℝ)*θ)) =
            aFull d.1*(2*(Real.cos θ - 1)*Real.cos ((d.1:ℝ)*θ)) by ring,htrig d]
        rw [lhs_eq]
        have hrhs_expand : ∑ d:Fin N,Δ2 d.1*(Real.cos ((d.1:ℝ)*θ)-1) =
            ∑ d:Fin N,Δ2 d.1*Real.cos ((d.1:ℝ)*θ) - ∑ d:Fin N,Δ2 d.1:=by
          simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
        rw [hrhs_expand,hsum_Δ2,sub_zero]
        dsimp [Δ2]
        simp_rw [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
        let gplus:ℕ→ℝ:=fun k=>aFull k*Real.cos (((k+1:ℕ):ℝ)*θ)
        let gminus:ℕ→ℝ:=fun k=>aFull ((k+1) % N)*Real.cos ((k:ℝ)*θ)
        have hgp_per : ∀ k,gplus (k+N)=gplus k:=fun k=>by
          dsimp [gplus];rw [ha_per k,show k+N+1=(k+1)+N by omega,hc_per (k+1)]
        have hs_m1 : ∑ d:Fin N,aFull (d.1+N-1)*Real.cos ((d.1:ℝ)*θ) =
            ∑ d:Fin N,aFull d.1*Real.cos (((d.1+1:ℕ):ℝ)*θ):=by
          have hs:=(hshift_sum (fun k=>aFull k*Real.cos (((k+1:ℕ):ℝ)*θ)) hgp_per).2
          rw [← hs]
          refine Finset.sum_congr rfl fun d _=>?_
          have eq_a:aFull ((d.1+N-1) % N)=aFull (d.1+N-1):=by dsimp [aFull,q123];simp
          have eq_c:Real.cos ((((d.1+N-1) % N+1:ℕ):ℝ)*θ)=Real.cos ((d.1:ℝ)*θ):=by
            by_cases hd0:d.1=0
            · rw [hd0,zero_add,Nat.mod_eq_of_lt (by omega),show N-1+1=N by omega]
              simpa using hc_per 0
            · rw [show d.1+N-1=(d.1-1)+1*N by omega,Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by omega),show d.1-1+1=d.1 by omega]
          rw [eq_a,eq_c]
        have hg2_per : ∀ k,aFull k*Real.cos (((k+N-1:ℕ):ℝ)*θ) =
            aFull (k+N)*Real.cos (((k+N+N-1:ℕ):ℝ)*θ):=fun k=>by
          rw [ha_per k,show k+N+N-1=(k+N-1)+N by omega,hc_per (k+N-1)]
        have hs_p1 : ∑ d:Fin N,aFull (d.1+1)*Real.cos ((d.1:ℝ)*θ) =
            ∑ d:Fin N,aFull d.1*Real.cos (((d.1+N-1:ℕ):ℝ)*θ):=by
          have hs:=(hshift_sum (fun k=>aFull k*Real.cos (((k+N-1:ℕ):ℝ)*θ)) (fun k=>(hg2_per k).symm)).1
          rw [← hs]
          refine Finset.sum_congr rfl fun d _=>?_
          have eq_a:aFull ((d.1+1) % N)=aFull (d.1+1):=by dsimp [aFull,q123];simp
          have eq_c:Real.cos ((((d.1+1) % N+N-1:ℕ):ℝ)*θ)=Real.cos ((d.1:ℝ)*θ):=by
            by_cases hdN:d.1+1=N
            · rw [hdN,Nat.mod_self,zero_add,show N-1=d.1 by omega]
            · rw [Nat.mod_eq_of_lt (by omega),show d.1+1+N-1=d.1+N by omega]
              exact hc_per d.1
          rw [eq_a,eq_c]
        rw [hs_m1,hs_p1]
        have eq_m2 : ∑ d:Fin N,2*aFull d.1*Real.cos ((d.1:ℝ)*θ) =
            ∑ d:Fin N,aFull d.1*(2*Real.cos ((d.1:ℝ)*θ)) :=
          Finset.sum_congr rfl fun d _=>by ring
        rw [eq_m2,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _=>by ring
      have hΔ2_neg : ∀ d:Fin N,d.1 ≠ 0→Δ2 d.1 < 0:=by
        intro d hd0
        let k:=q123 N d.1
        have hk1:1 ≤ k:=by
          by_contra h0
          have kz:k=0:=by omega
          exact hd0 (by have h:=(q126 N d.1 hNpos).mp kz;rwa [Nat.mod_eq_of_lt d.2] at h)
        have hkM:k ≤ N/2:=q124 N d.1 hNpos
        have hc:=hconc k hk1 hkM
        dsimp [Δ2,aFull]
        by_cases hle:d.1 ≤ N-d.1
        · have hk_eq:k=d.1:=by dsimp [k,q123];rw [Nat.mod_eq_of_lt d.2];omega
          rw [hk_eq] at hc
          exact hc
        · have hk_eq:k=N-d.1:=by dsimp [k,q123];rw [Nat.mod_eq_of_lt d.2];omega
          rw [hk_eq] at hc
          have eq_prev:q123 N (d.1+N-1)=q123 N ((N-d.1)+1):=by
            have hd_pos:1 ≤ d.1:=by omega
            have:(N-d.1)+1=N-(d.1-1):=by omega
            rw [this,show d.1+N-1=(d.1-1)+1*N by omega,q127,
              ← Nat.mod_eq_of_lt (by omega:d.1-1 < N),q128 N (d.1-1) hNpos,
              Nat.mod_eq_of_lt (by omega)]
          have eq_cur:q123 N d.1=q123 N (N-d.1):=by
            rw [← Nat.mod_eq_of_lt d.2,q128 N d.1 hNpos,Nat.mod_eq_of_lt d.2]
          have eq_next:q123 N (d.1+1)=q123 N ((N-d.1)+N-1):=by
            by_cases hN1:d.1+1=N
            · have h1:q123 N (d.1+1)=0 :=
                (q126 N (d.1+1) hNpos).mpr (by rw [hN1,Nat.mod_self])
              have h2:q123 N ((N-d.1)+N-1)=0 :=
                (q126 N ((N-d.1)+N-1) hNpos).mpr (by
                  rw [show (N-d.1)+N-1=N by omega,Nat.mod_self])
              rw [h1,h2]
            · have hlt:d.1+1 < N:=by omega
              rw [show (N-d.1)+N-1=(N-(d.1+1))+1*N by omega,q127,
                ← Nat.mod_eq_of_lt hlt,q128 N (d.1+1) hNpos,Nat.mod_eq_of_lt hlt]
          rw [eq_prev,eq_cur,eq_next]
          linarith only [hc]
      have hsum_pos:0 < ∑ d:Fin N,Δ2 d.1*(Real.cos ((d.1:ℝ)*θ)-1):=by
        refine Finset.sum_pos' ?_ ⟨⟨1,by omega⟩,Finset.mem_univ _,?_⟩
        · intro d _
          by_cases hd0:d.1=0
          · rw [hd0];simp
          · exact mul_nonneg_of_nonpos_of_nonpos (hΔ2_neg d hd0).le (sub_nonpos.mpr (Real.cos_le_one _))
        · have hd1 : Δ2 1 < 0:=hΔ2_neg ⟨1,by omega⟩ (by norm_num)
          have hc1:Real.cos (((⟨1,by omega⟩:Fin N).1:ℝ)*θ)-1 < 0:=by
            simpa using sub_neg.mpr hcos_lt
          exact mul_pos_of_neg_of_neg hd1 hc1
      rw [← hbyparts] at hsum_pos
      linarith only [hmul0,hsum_pos]
  have hhat : ∀ r:Fin N,∑ j:Fin N,(v j:ℂ)*ω r ^ j.1=0 :=
    fun r=>(mul_eq_zero.mp (hDFT_eq r)).resolve_left (hlam_ne r)
  ext j0
  have hinv : ∑ r:Fin N,(∑ j:Fin N,(v j:ℂ)*ω r ^ j.1)*ω r ^ (N-j0.1)=0 :=
    Finset.sum_eq_zero fun r _=>by rw [hhat r,zero_mul]
  simp_rw [Finset.sum_mul] at hinv
  rw [Finset.sum_comm] at hinv
  have horth : ∀ j:Fin N,∑ r:Fin N,((v j:ℂ)*ω r ^ j.1)*ω r ^ (N-j0.1) =
      if j=j0 then (N:ℂ)*(v j0:ℂ) else 0:=by
    intro j
    let ζ : ℂ:=Complex.exp (2*Real.pi*Complex.I*((j.1+(N-j0.1):ℕ):ℂ)/(N:ℂ))
    have hterm : ∀ r:Fin N,((v j:ℂ)*ω r ^ j.1)*ω r ^ (N-j0.1)=(v j:ℂ)*ζ ^ r.1:=by
      intro r
      dsimp [ω,ζ]
      rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_nat_mul,mul_assoc,← Complex.exp_add]
      congr 2
      push_cast;ring
    simp_rw [hterm,← Finset.mul_sum]
    have hζN : ζ ^ N=1:=by
      dsimp [ζ];rw [← Complex.exp_nat_mul]
      have hEq:(N:ℂ)*(2*Real.pi*Complex.I*((j.1+(N-j0.1):ℕ):ℂ)/(N:ℂ)) =
          ((j.1+(N-j0.1):ℕ):ℂ)*(2*Real.pi*Complex.I):=by field_simp [hNC]
      rw [hEq,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
    by_cases hj:j=j0
    · subst hj;rw [if_pos rfl]
      have hζ1 : ζ=1:=by
        dsimp [ζ]
        have hEq:j.1+(N-j.1)=N:=by omega
        rw [hEq,show (2:ℂ)*Real.pi*Complex.I*(N:ℂ)/(N:ℂ)=2*Real.pi*Complex.I by field_simp [hNC]]
        exact Complex.exp_two_pi_mul_I
      simp [hζ1,mul_comm]
    · rw [if_neg hj]
      have hζ_ne1 : ζ ≠ 1:=by
        intro h1;dsimp [ζ] at h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k,hk⟩
        have h2pi:(2*Real.pi*Complex.I:ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
        have hk_eq:((j.1+(N-j0.1):ℕ):ℂ)=(k:ℂ)*(N:ℂ):=by
          have hdiv:=congrArg (fun z:ℂ=>z*(N:ℂ)/(2*Real.pi*Complex.I)) hk
          field_simp [hNC,h2pi] at hdiv
          linear_combination hdiv
        have hk_im:((j.1+(N-j0.1):ℕ):ℝ)=(k:ℝ)*(N:ℝ):=by
          have:=congrArg Complex.re hk_eq;simpa using this
        have hbound1:(0:ℝ) < ((j.1+(N-j0.1):ℕ):ℝ):=by exact_mod_cast (by omega:0 < j.1+(N-j0.1))
        have hbound2:((j.1+(N-j0.1):ℕ):ℝ) < 2*(N:ℝ):=by exact_mod_cast (by omega:j.1+(N-j0.1) < 2*N)
        have hneN:j.1+(N-j0.1) ≠ N:=by
          intro he;apply hj;apply Fin.ext;omega
        have hk_int:k=1:=by
          have:(0:ℝ) < (k:ℝ)*(N:ℝ):=by linarith only [hbound1,hk_im]
          have hk_pos:(0:ℤ) < k:=by rw [← Int.cast_pos (R:=ℝ)];nlinarith only [this,hNR]
          have hk_lt:k < 2:=by rw [← Int.cast_lt (R:=ℝ)];push_cast;nlinarith only [hbound2,hk_im,hNR]
          omega
        rw [hk_int,Int.cast_one,one_mul] at hk_im
        exact hneN (by exact_mod_cast hk_im)
      have hsum0 : ∑ r:Fin N,ζ ^ r.1=0:=by
        rw [Fin.sum_univ_eq_sum_range (fun r=>ζ ^ r) N,geom_sum_eq hζ_ne1,hζN,sub_self,zero_div]
      rw [hsum0,mul_zero]
  simp_rw [horth] at hinv
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ j0)] at hinv
  have hv0:(v j0:ℂ)=0:=(mul_eq_zero.mp hinv).resolve_left hNC
  exact Complex.ofReal_eq_zero.mp hv0
lemma q138 (N:ℕ) (hN:5 ≤ N) (a:ℕ→ℝ) (c:ℝ)
    (ha0:a 0=1)
    (hoff : ∀ d,1 ≤ d→d ≤ N/2→1 < a d∧a d < 2)
    (hinc : ∀ x y,x < y→y ≤ N/2→a x < a y)
    (hconc : ∀ d,1 ≤ d→d ≤ N/2 →
      a (q123 N (d+N-1))-2*a (q123 N d)+a (q123 N (d+1)) < 0)
    (hc_pos:0 < c)
    (heqs : ∀ d,d ≤ N/2 →
      (N:ℝ)*(3*a d-a d ^ 3) -
        2*c*((N:ℝ)*(∑ j:Fin N,a (q123 N j.1)*a (q123 N ((d+N-j.1) % N))) -
          (∑ j:Fin N,a (q123 N j.1)) ^ 2)=0) :
    ∃ K:ShapeMatrix (N-1),
      HasRegularMorley K∧NoReflection K:=by
  have hNpos:0 < N:=by omega
  have hNR:(0:ℝ) < (N:ℝ):=Nat.cast_pos.mpr hNpos
  have hN1:N-1+1=N:=by omega
  let e:Fin (N-1+1) ≃ Fin N:=finCongr hN1
  let K:=q131 N a
  let σ : ℝ:=∑ j:Fin N,a (q123 N j.1)
  have hpos_d : ∀ d,d ≤ N/2→0 < a d:=by
    intro d hd
    by_cases hd0:d=0
    · rw [hd0,ha0];norm_num
    · exact lt_trans zero_lt_one (hoff d (Nat.pos_of_ne_zero hd0) hd).1
  have hσ_pos:0 < σ:=Finset.sum_pos (fun j _=>hpos_d _ (q124 N j.1 hNpos)) ⟨⟨0,hNpos⟩,Finset.mem_univ _⟩
  let d0:ℝ:=Real.sqrt c/2
  let s0:ℝ:=1/(d0*σ)
  have hd0_pos:0 < d0:=div_pos (Real.sqrt_pos.mpr hc_pos) zero_lt_two
  have hs0_pos:0 < s0:=div_pos zero_lt_one (mul_pos hd0_pos hσ_pos)
  have h4d2:4*d0 ^ 2=c:=by
    dsimp [d0];rw [div_pow,Real.sq_sqrt hc_pos.le];ring
  let dVec:Fin N→ℝ:=fun _=>d0
  let SVec:Fin N→ℝ:=fun _=>s0
  have hmod_sub : ∀ a b:ℕ,a < N→b < N→(a+N-b) % N=if b ≤ a then a-b else a+N-b:=by
    intro a b ha hb
    split_ifs with hba
    · rw [show a+N-b=(a-b)+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hdiff_bij : ∀ x:Fin N,
      Function.Bijective (fun y:Fin N=>(⟨(x.1+N-y.1) % N,Nat.mod_lt _ hNpos⟩:Fin N)):=by
    intro x
    refine ⟨fun y1 y2 h=>Fin.ext ?_,fun d=>?_⟩
    · have hv:=congrArg Fin.val h;dsimp at hv
      rw [hmod_sub x.1 y1.1 x.2 y1.2,hmod_sub x.1 y2.1 x.2 y2.2] at hv
      split_ifs at hv <;> omega
    · refine ⟨⟨(x.1+N-d.1) % N,Nat.mod_lt _ hNpos⟩,Fin.ext ?_⟩
      dsimp
      rw [hmod_sub x.1 d.1 x.2 d.2]
      split_ifs with hdx
      · rw [show x.1+N-(x.1-d.1)=d.1+1*N by omega,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt d.2]
      · rw [show x.1+N-(x.1+N-d.1)=d.1 by omega,Nat.mod_eq_of_lt d.2]
  have hrowK : ∀ x:Fin N,∑ y:Fin N,K x y=σ:=by
    intro x
    refine Fintype.sum_bijective (fun y:Fin N=>(⟨(x.1+N-y.1) % N,Nat.mod_lt _ hNpos⟩:Fin N))
      (hdiff_bij x) _ (fun (d:Fin N)=>a (q123 N d.1)) (fun (y:Fin N)=>?_)
    dsimp [K,q131]
    simp only [q123,Nat.mod_mod]
  have hconv : ∀ x y:Fin N,∀ k0:ℕ,k0 < N→k0=(x.1+N-y.1) % N →
      ∑ p:Fin N,K x p*K p y=∑ j:Fin N,a (q123 N j.1)*a (q123 N ((k0+N-j.1) % N)):=by
    intro x y k0 hk0_lt hk0
    refine Fintype.sum_bijective (fun p:Fin N=>(⟨(x.1+N-p.1) % N,Nat.mod_lt _ hNpos⟩:Fin N))
      (hdiff_bij x) _ (fun (j:Fin N)=>a (q123 N j.1)*a (q123 N ((k0+N-j.1) % N))) (fun (p:Fin N)=>?_)
    dsimp [K,q131]
    have h1:q123 N (x.1+N-p.1)=q123 N ((x.1+N-p.1) % N):=by simp [q123]
    have hmod:(k0+N-(x.1+N-p.1) % N) % N=(p.1+N-y.1) % N:=by
      have hp_lt:(x.1+N-p.1) % N < N:=Nat.mod_lt _ hNpos
      rw [hmod_sub k0 ((x.1+N-p.1) % N) hk0_lt hp_lt,hmod_sub p.1 y.1 p.2 y.2,
        hk0,hmod_sub x.1 y.1 x.2 y.2,hmod_sub x.1 p.1 x.2 p.2]
      split_ifs <;> omega
    have h2:q123 N (p.1+N-y.1)=q123 N ((k0+N-(x.1+N-p.1) % N) % N):=by
      simp only [q123,hmod,Nat.mod_mod]
    rw [h1,h2]
  have hd_eq_dot : ∀ x,∑ p:Fin N,dVec p*K x p=d0*σ:=by
    intro x
    simp only [dVec,← Finset.mul_sum,hrowK x]
  have hd_col_dot : ∀ y,∑ p:Fin N,dVec p*K p y=d0*σ:=by
    intro y
    have hs : ∑ p:Fin N,dVec p*K p y=∑ p:Fin N,dVec p*K y p :=
      Finset.sum_congr rfl fun p _=>by dsimp [K];rw [q132]
    rw [hs];exact hd_eq_dot y
  have hdKS : ∀ p:Fin N,dVec p*∑ b:Fin N,K p b*SVec b=1:=by
    intro p
    simp only [dVec,SVec,← Finset.sum_mul,hrowK p]
    dsimp [s0]
    have hne:d0*σ ≠ 0:=mul_ne_zero hd0_pos.ne' hσ_pos.ne'
    field_simp [hne]
  have hgram : ∀ x y:Fin N,(3*K x y-K x y ^ 3)/2 =
      4*(∑ p:Fin N,dVec p ^ 2*K x p*K p y -
        (∑ p:Fin N,dVec p*K x p)*(∑ q:Fin N,dVec q*K q y)/(Fintype.card (Fin N):ℝ)):=by
    intro x y
    rw [hd_eq_dot x,hd_col_dot y,Fintype.card_fin]
    have h4mul : ∀ Ssum:ℝ,4*(d0 ^ 2*Ssum-d0*σ*(d0*σ)/(N:ℝ)) =
        c*(Ssum - σ ^ 2/(N:ℝ)):=by
      intro Ssum;rw [← h4d2];ring
    have hsq_sum : ∑ p:Fin N,dVec p ^ 2*K x p*K p y=d0 ^ 2*∑ p:Fin N,K x p*K p y:=by
      simp only [dVec,Finset.mul_sum,mul_assoc]
    rw [hsq_sum,h4mul]
    let k_xy:=(x.1+N-y.1) % N
    let d:=q123 N (x.1+N-y.1)
    have hd_ltN:d < N:=lt_of_le_of_lt (q124 N _ hNpos) (by omega)
    have hd_leM:d ≤ N/2:=q124 N _ hNpos
    have hconv_d : ∑ p:Fin N,K x p*K p y =
        ∑ j:Fin N,a (q123 N j.1)*a (q123 N ((d+N-j.1) % N)):=by
      by_cases hle:k_xy ≤ N-k_xy
      · have hd_eq:d=k_xy:=by dsimp [d,q123,k_xy];omega
        rw [hd_eq]
        exact hconv x y k_xy (Nat.mod_lt _ hNpos) rfl
      · have hd_sub:d=N-k_xy:=by dsimp [d,q123];omega
        have hk:k_xy=if y.1 ≤ x.1 then x.1-y.1 else x.1+N-y.1:=hmod_sub x.1 y.1 x.2 y.2
        have hyx:(y.1+N-x.1) % N=if x.1 ≤ y.1 then y.1-x.1 else y.1+N-x.1:=hmod_sub y.1 x.1 y.2 x.2
        have hd_eq:d=(y.1+N-x.1) % N:=by
          rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
          · have hk1:k_xy=x.1+N-y.1:=by rw [hk,if_neg (by omega)]
            have hy1:(y.1+N-x.1) % N=y.1-x.1:=by rw [hyx,if_pos (by omega)]
            rw [hd_sub,hk1,hy1];omega
          · have hk1:k_xy=0:=by rw [hk,if_pos (by omega)];omega
            exfalso;apply hle;omega
          · have hk1:k_xy=x.1-y.1:=by rw [hk,if_pos (by omega)]
            have hy1:(y.1+N-x.1) % N=y.1+N-x.1:=by rw [hyx,if_neg (by omega)]
            rw [hd_sub,hk1,hy1];omega
        have hsymm : ∑ p:Fin N,K x p*K p y=∑ p:Fin N,K y p*K p x:=by
          refine Finset.sum_congr rfl fun p _=>?_
          dsimp [K];rw [q132 N a x p,q132 N a p y,mul_comm]
        rw [hsymm]
        exact hconv y x d hd_ltN hd_eq
    rw [hconv_d]
    have heq_d:=heqs d hd_leM
    have hKeq:K x y=a d:=rfl
    rw [hKeq]
    have heq_div:=congrArg (fun z=>z/(2*(N:ℝ))) heq_d
    simp only [zero_div] at heq_div
    dsimp [σ]
    field_simp [hNR.ne'] at heq_div ⊢
    linarith only [heq_div]
  have hcard_ne:(Fintype.card (Fin N):ℝ) ≠ 0:=by simpa using hNR.ne'
  refine ⟨fun i j=>K (e i) (e j),?_,?_⟩
  · refine q41 e K dVec SVec
      (q132 N a) (q133 N a ha0)
      (q134 N a hoff) (fun _=>hd0_pos) (fun _=>hs0_pos)
      (q137 N hN a hpos_d hconc)
      hgram (q55 K dVec SVec hgram hdKS hcard_ne)
  · exact q42 e K (q136 N hN a hinc)
def q139 (N S Sc RInt:Nat) (x:List Int) (C:List (List Int)):Bool :=
  let M:=N/2
  let nv:=M+1
  let vs:=(List.range nv).map (fun i=>jVar i (x.getD i 0) 0 nv S)
  let cVar:=vs.getD M default
  let one:=q19 (S:Int) nv
  let aJ:=fun j:Nat=>if j % N == 0 then one else vs.getD (q123 N j-1) default
  let jm:=fun u v:Jet=>jMul u v S 0 RInt
  let sig:=q57 aJ (N-1)
  let sig2:=jm sig sig
  let jets:=(List.range (M+1)).map (fun d =>
    let k2:=q57 (fun j=>jm (aJ j) (aJ ((d+N-j % N) % N))) (N-1)
    let cd:=aJ d
    let cd3:=jm (jm cd cd) cd
    let lhs:=q21 (N:Int) (jSub (q21 3 cd) cd3)
    let rhs:=q21 2 (jm cVar (jSub (q21 (N:Int) k2) sig2))
    jSub lhs rhs)
  decide (5 ≤ N) && decide (0 < S) && decide (x.length == nv) &&
  q25 nv S Sc 0 RInt C jets &&
  decide ((S:Int) < x.getD 0 0-(RInt:Int)) &&
  decide (x.getD (M-1) 0+(RInt:Int) < 2*(S:Int)) &&
  decide (0 < x.getD M 0-(RInt:Int)) &&
  (List.range (M-1)).all (fun i=>decide (x.getD i 0+(RInt:Int) < x.getD (i+1) 0-(RInt:Int))) &&
  (List.range M).all (fun i =>
    let d:=i+1
    let cPrev:=if d == 1 then (S:Int) else x.getD (d-2) 0
    let cCurr:=x.getD (d-1) 0
    let nxtIdx:=min (d+1) (N-d-1)
    let cNext:=x.getD (nxtIdx-1) 0
    decide (cPrev-2*cCurr+cNext+4*(RInt:Int) < 0))
lemma q140 {α : Type*} [Inhabited α] (f:Nat→α) (n i:Nat) (hi:i < n) :
    ((List.range n).map f).getD i default=f i:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
  rfl
lemma q141 (N S Sc RInt:Nat) (x:List Int) (C:List (List Int))
    (hcert:q139 N S Sc RInt x C=true) :
    ∃ K:ShapeMatrix (N-1),
      HasRegularMorley K∧NoReflection K:=by
  dsimp only [q139] at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨hN,hS⟩,hxlen⟩,hban⟩,hx0⟩,hxm1⟩,hxc⟩,hinc_b⟩,hconc_b⟩
  simp only [decide_eq_true_eq] at hN hS hx0 hxm1 hxc
  simp only [beq_iff_eq] at hxlen
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hinc_b hconc_b
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hNpos:0 < N:=by omega
  let M:=N/2
  let nv:=M+1
  have h0δ : |(0:ℝ)| ≤ (0:Nat)/(S:ℝ):=by simp
  let vs:=(List.range nv).map (fun i=>jVar i (x.getD i 0) 0 nv S)
  let cVar:=vs.getD M default
  let one:=q19 (S:Int) nv
  let aJ:=fun j:Nat=>if j % N == 0 then one else vs.getD (q123 N j-1) default
  let jm:=fun u v:Jet=>jMul u v S 0 RInt
  let sig:=q57 aJ (N-1)
  let sig2:=jm sig sig
  let jets:=(List.range (M+1)).map (fun d =>
    let k2:=q57 (fun j=>jm (aJ j) (aJ ((d+N-j % N) % N))) (N-1)
    let cd:=aJ d
    let cd3:=jm (jm cd cd) cd
    let lhs:=q21 (N:Int) (jSub (q21 3 cd) cd3)
    let rhs:=q21 2 (jm cVar (jSub (q21 (N:Int) k2) sig2))
    jSub lhs rhs)
  have hvs_eq : ∀ i,i < nv→vs.getD i default=jVar i (x.getD i 0) 0 nv S :=
    fun i hi=>q140 _ nv i hi
  let varFn:Nat→ℝ→(Fin nv→ℝ)→ℝ:=fun i _ u =>
    if hi:i < nv then (x.getD i 0:ℝ)/S+u ⟨i,hi⟩ else 0
  let c_fn:ℝ→(Fin nv→ℝ)→ℝ:=varFn M
  let a_fn:Nat→ℝ→(Fin nv→ℝ)→ℝ:=fun j d u =>
    if j % N=0 then 1 else varFn (q123 N j-1) d u
  have hvc:q56 S 0 RInt cVar c_fn:=by
    dsimp [cVar];rw [hvs_eq M (by omega)]
    exact (q28 (m:=nv) (hInt:=0) (RInt:=RInt) hS ⟨M,by omega⟩ (x.getD M 0) 0).congr_fn fun _ u=>by
      dsimp [c_fn,varFn];rw [dif_pos (by omega)];simp
  have hva : ∀ j:Nat,q56 S 0 RInt (aJ j) (a_fn j):=by
    intro j
    dsimp [aJ]
    by_cases hz:j % N=0
    · rw [if_pos (beq_iff_eq.mpr hz)]
      exact (q26 (m:=nv) (S:=S) (hInt:=0) (RInt:=RInt) (S:Int)).congr_fn fun _ _=>by
        dsimp [a_fn];rw [if_pos hz,Int.cast_natCast,div_self hSR.ne']
    · rw [if_neg (mt beq_iff_eq.mp hz)]
      have hc1:1 ≤ q123 N j:=by
        by_contra h0;exact hz ((q126 N j hNpos).mp (by omega))
      have hcm:q123 N j ≤ M:=q124 N j hNpos
      have hlt:q123 N j-1 < nv:=by omega
      rw [hvs_eq _ hlt]
      exact (q28 (m:=nv) (hInt:=0) (RInt:=RInt) hS ⟨q123 N j-1,hlt⟩ (x.getD (q123 N j-1) 0) 0).congr_fn fun _ _=>by
        dsimp [a_fn,varFn];rw [if_neg hz,dif_pos hlt];ring
  have hvsig:q56 S 0 RInt sig (fun d u=>∑ j ∈ Finset.range N,a_fn j d u):=by
    have hEq:N-1+1=N:=by omega
    exact (q58 aJ a_fn hva (N-1)).congr_fn fun _ _=>by rw [hEq]
  have hvsig2:q56 S 0 RInt sig2 (fun d u=>(∑ j ∈ Finset.range N,a_fn j d u)*(∑ j ∈ Finset.range N,a_fn j d u)) :=
    q36 hS hvsig hvsig
  let F:ℝ→(Fin nv→ℝ)→(Fin nv→ℝ):=fun d u di =>
    let k2:=∑ j ∈ Finset.range N,a_fn j d u*a_fn ((di.1+N-j % N) % N) d u
    let cd:=a_fn di.1 d u
    let sig_v:=∑ j ∈ Finset.range N,a_fn j d u
    (N:ℝ)*(3*cd-cd ^ 3)-2*c_fn d u*((N:ℝ)*k2-sig_v*sig_v)
  have hvalid : ∀ j:Fin nv,q56 S 0 RInt (jets.getD j.1 default) (fun d u=>F d u j):=by
    intro j
    rw [show jets.getD j.1 default=_ from q140 _ (M+1) j.1 j.2]
    have hvk2:q56 S 0 RInt
        (q57 (fun i=>jm (aJ i) (aJ ((j.1+N-i % N) % N))) (N-1))
        (fun d u=>∑ i ∈ Finset.range N,a_fn i d u*a_fn ((j.1+N-i % N) % N) d u):=by
      have hEq:N-1+1=N:=by omega
      exact (q58
        (fun i=>jm (aJ i) (aJ ((j.1+N-i % N) % N)))
        (fun i d u=>a_fn i d u*a_fn ((j.1+N-i % N) % N) d u)
        (fun i=>q36 hS (hva i) (hva _)) (N-1)).congr_fn fun _ _=>by rw [hEq]
    have hcd:=hva j.1
    have hcd3:=q36 hS (q36 hS hcd hcd) hcd
    have hlhs:=q33 (N:Int) (q32 (q33 3 hcd) hcd3)
    have hrhs:=q33 2 (q36 hS hvc (q32 (q33 (N:Int) hvk2) hvsig2))
    exact (q32 hlhs hrhs).congr_fn fun d u=>by
      dsimp only [F];simp only [Int.cast_natCast,Int.cast_ofNat];ring
  have hban' : q25 nv S Sc 0 RInt C jets=true:=hban
  obtain ⟨u,hu,huF⟩:=q40 S Sc 0 RInt C jets F hban' hvalid 0 h0δ
  let a:ℕ→ℝ:=fun d=>a_fn d 0 u
  let c:ℝ:=c_fn 0 u
  have hbox : ∀ i (hi:i < nv),
      ((x.getD i 0-(RInt:Int):Int):ℝ)/S ≤ varFn i 0 u ∧
      varFn i 0 u ≤ ((x.getD i 0+(RInt:Int):Int):ℝ)/S:=by
    intro i hi
    have hb:=abs_le.mp (q51 hu ⟨i,hi⟩)
    dsimp [varFn];rw [dif_pos hi];push_cast
    constructor
    · rw [sub_div];linarith only [hb.1]
    · rw [add_div];linarith only [hb.2]
  have ha0:a 0=1:=by simp [a,a_fn]
  have ha_val : ∀ d,1 ≤ d→d ≤ M→a d=varFn (d-1) 0 u:=by
    intro d hd1 hdM
    have hd_mod:d % N ≠ 0:=by
      rw [Nat.mod_eq_of_lt (by omega)];omega
    have hci:q123 N d=d:=by
      dsimp [q123];rw [Nat.mod_eq_of_lt (by omega)];omega
    dsimp [a,a_fn];rw [if_neg hd_mod,hci]
  have ha_box : ∀ d,1 ≤ d→d ≤ M →
      ((x.getD (d-1) 0-(RInt:Int):Int):ℝ)/S ≤ a d ∧
      a d ≤ ((x.getD (d-1) 0+(RInt:Int):Int):ℝ)/S:=by
    intro d hd1 hdM
    rw [ha_val d hd1 hdM]
    exact hbox (d-1) (by omega)
  have hc_pos:0 < c:=by
    have hbm:=(hbox M (by omega)).1
    have hlt:(0:ℝ) < ((x.getD M 0-(RInt:Int):Int):ℝ)/S :=
      div_pos (by exact_mod_cast hxc) hSR
    exact lt_of_lt_of_le hlt hbm
  have ha1_gt:1 < a 1:=by
    have h1:=(ha_box 1 (by omega) (by omega)).1
    have hlt:(1:ℝ) < ((x.getD 0 0-(RInt:Int):Int):ℝ)/S:=(one_lt_div hSR).mpr (by exact_mod_cast hx0)
    exact lt_of_lt_of_le hlt h1
  have haM_lt:a M < 2:=by
    have h2:=(ha_box M (by omega) (le_refl M)).2
    have hlt:((x.getD (M-1) 0+(RInt:Int):Int):ℝ)/S < 2:=(div_lt_iff₀ hSR).mpr (by exact_mod_cast hxm1)
    exact lt_of_le_of_lt h2 hlt
  have ha_step : ∀ i,i < M-1→a (i+1) < a (i+2):=by
    intro i hi
    have hhi:=(ha_box (i+1) (by omega) (by omega)).2
    have hlo:=(ha_box (i+2) (by omega) (by omega)).1
    have hlt:((x.getD i 0+(RInt:Int):Int):ℝ)/S <
        ((x.getD (i+1) 0-(RInt:Int):Int):ℝ)/S :=
      div_lt_div_of_pos_right (by exact_mod_cast hinc_b i hi) hSR
    exact lt_of_le_of_lt hhi (lt_of_lt_of_le hlt hlo)
  have hinc : ∀ x y,x < y→y ≤ N/2→a x < a y:=by
    intro x0 y0 hxy hyM
    have hchain : ∀ k d,d+k ≤ M→0 < k→a d < a (d+k):=by
      intro k
      induction k with
      | zero=>intro _ _ hk0;omega
      | succ k ih =>
        intro d hdk _
        by_cases hk0:k=0
        · subst hk0
          by_cases hd0:d=0
          · subst hd0;simpa [ha0] using ha1_gt
          · have hst:=ha_step (d-1) (by omega)
            rw [show (d-1)+1=d by omega,show (d-1)+2=d+1 by omega] at hst
            exact hst
        · have hst:=ha_step (d+k-1) (by omega)
          rw [show (d+k-1)+1=d+k by omega,show (d+k-1)+2=d+(k+1) by omega] at hst
          exact lt_trans (ih d (by omega) (Nat.pos_of_ne_zero hk0)) hst
    simpa [Nat.add_sub_of_le hxy.le] using hchain (y0-x0) x0 (by omega) (by omega)
  have hoff : ∀ d,1 ≤ d→d ≤ N/2→1 < a d∧a d < 2:=by
    intro d hd1 hdM
    have h1:1 < a d:=by
      have hi:=hinc 0 d (by omega) hdM
      rwa [ha0] at hi
    have h2:a d < 2:=by
      by_cases hdm:d=M
      · rw [hdm];exact haM_lt
      · exact lt_trans (hinc d M (by omega) (le_refl M)) haM_lt
    exact ⟨h1,h2⟩
  have ha_per : ∀ k,a (q123 N k)=a_fn k 0 u:=by
    intro k
    dsimp [a,a_fn]
    by_cases kz:k % N=0
    · have hcz:q123 N k=0:=(q126 N k hNpos).mpr kz
      rw [if_pos kz,hcz,if_pos (by norm_num)]
    · have hc1:1 ≤ q123 N k:=by
        by_contra h0;exact kz ((q126 N k hNpos).mp (by omega))
      have hcm:q123 N k ≤ N/2:=q124 N k hNpos
      have hcmod:(q123 N k) % N ≠ 0:=by
        rw [Nat.mod_eq_of_lt (by omega)];omega
      have hcc:q123 N (q123 N k)=q123 N k:=by
        dsimp [q123];rw [Nat.mod_eq_of_lt (by omega)];omega
      rw [if_neg kz,if_neg hcmod,hcc]
  have hconc : ∀ d,1 ≤ d→d ≤ N/2 →
      a (q123 N (d+N-1))-2*a (q123 N d)+a (q123 N (d+1)) < 0:=by
    intro d hd1 hdM
    have hb_i:=hconc_b (d-1) (by omega)
    rw [show d-1+1=d by omega] at hb_i
    let cPrev:=if d == 1 then (S:Int) else x.getD (d-2) 0
    let cCurr:=x.getD (d-1) 0
    let nxtIdx:=min (d+1) (N-d-1)
    let cNext:=x.getD (nxtIdx-1) 0
    have hprev_eq:q123 N (d+N-1)=d-1:=by
      rw [show d+N-1=(d-1)+1*N by omega,q127,q123,Nat.mod_eq_of_lt (by omega)]
      omega
    have hcur_eq:q123 N d=d:=by
      dsimp [q123];rw [Nat.mod_eq_of_lt (by omega)];omega
    have hnxt_eq:q123 N (d+1)=nxtIdx:=by
      dsimp [q123,nxtIdx];rw [Nat.mod_eq_of_lt (by omega),show N-(d+1)=N-d-1 by omega]
    have h1:a (q123 N (d+N-1)) ≤ ((cPrev:ℝ)+(RInt:ℝ))/S:=by
      rw [hprev_eq]
      by_cases hd1e:d=1
      · subst hd1e;simp [cPrev,ha0]
        rw [le_div_iff₀ hSR];linarith only [show (0:ℝ) ≤ RInt from Nat.cast_nonneg _]
      · have hd2:2 ≤ d:=by omega
        have hb:=(ha_box (d-1) (by omega) (by omega)).2
        have hcpe:cPrev=x.getD (d-2) 0:=if_neg (mt beq_iff_eq.mp hd1e)
        rw [hcpe];rw [show d-1-1=d-2 by omega] at hb
        push_cast at hb ⊢;exact hb
    have h2:((cCurr:ℝ)-(RInt:ℝ))/S ≤ a (q123 N d):=by
      rw [hcur_eq]
      have hb:=(ha_box d hd1 hdM).1
      push_cast at hb;exact hb
    have hnxt_bnd:1 ≤ nxtIdx∧nxtIdx ≤ M:=by
      dsimp [nxtIdx,M]
      by_cases hdm:d=N/2
      · subst hdm;omega
      · omega
    have h3:a (q123 N (d+1)) ≤ ((cNext:ℝ)+(RInt:ℝ))/S:=by
      rw [hnxt_eq]
      have hb:=(ha_box nxtIdx hnxt_bnd.1 hnxt_bnd.2).2
      push_cast at hb;exact hb
    have hlt_r:((cPrev-2*cCurr+cNext+4*(RInt:Int):Int):ℝ)/S < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hb_i) hSR
    push_cast at hlt_r
    rw [add_div,add_div,sub_div] at hlt_r
    rw [add_div] at h1 h3;rw [sub_div] at h2;rw [mul_div_assoc,mul_div_assoc] at hlt_r
    linarith only [h1,h2,h3,hlt_r]
  have heqs : ∀ d,d ≤ N/2 →
      (N:ℝ)*(3*a d-a d ^ 3) -
        2*c*((N:ℝ)*(∑ j:Fin N,a (q123 N j.1)*a (q123 N ((d+N-j.1) % N))) -
          (∑ j:Fin N,a (q123 N j.1)) ^ 2)=0:=by
    intro d hdM
    have hd:=congr_fun huF ⟨d,by omega⟩
    dsimp only [F] at hd
    have hsum1:(∑ j:Fin N,a (q123 N j.1))=∑ j ∈ Finset.range N,a_fn j 0 u:=by
      rw [Fin.sum_univ_eq_sum_range (fun j=>a (q123 N j)) N]
      exact Finset.sum_congr rfl fun j _=>ha_per j
    have hsum2:(∑ j:Fin N,a (q123 N j.1)*a (q123 N ((d+N-j.1) % N))) =
        ∑ j ∈ Finset.range N,a_fn j 0 u*a_fn ((d+N-j % N) % N) 0 u:=by
      rw [Fin.sum_univ_eq_sum_range (fun j=>a (q123 N j)*a (q123 N ((d+N-j) % N))) N]
      refine Finset.sum_congr rfl fun j hj=>?_
      rw [Finset.mem_range] at hj
      rw [ha_per j,ha_per ((d+N-j) % N),Nat.mod_eq_of_lt hj]
    have hcd_eq:a d=a_fn d 0 u:=rfl
    rw [hsum1,hsum2,hcd_eq]
    dsimp only [c];rw [pow_two];exact hd
  exact q138 N hN a c ha0 hoff hinc hconc hc_pos heqs
end FamilyCirculant
section FamilyInvolution
def q142 (p:Nat × Nat):Nat × Nat :=
  if p.1 ≤ p.2 then p else (p.2,p.1)
def q143 (a b:Nat × Nat):Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
def q144 (sigma:List Nat) (i j:Nat):Nat × Nat :=
  let p1:=q142 (i,j)
  let p2:=q142 (sigma.getD i 0,sigma.getD j 0)
  if q143 p2 p1 then p2 else p1
def q145 {α : Type*} [BEq α] (acc:List α) (x : α):List α :=
  if acc.contains x then acc else acc ++ [x]
def q146 (N:Nat) (sigma:List Nat):List (Nat × Nat) :=
  (List.range N).foldl (fun acc i =>
    (List.range (N-i)).foldl (fun acc2 dj =>
      q145 acc2 (q144 sigma i (i+dj))) acc) []
def q147 (po:List (Nat × Nat)):List (Nat × Nat) :=
  po.filter (fun p=>p.1 < p.2)
def q148 (N:Nat) (sigma:List Nat):List Nat :=
  (List.range N).foldl (fun acc i =>
    q145 acc (min i (sigma.getD i 0))) []
def q149 {α : Type*} [BEq α] (xs:List α) (a : α):Nat :=
  xs.findIdx (· == a)
def q150 (sigma:List Nat) (q163:List (Nat × Nat)) (i j:Nat):Nat :=
  q149 q163 (q144 sigma i j)
def q151 (sigma:List Nat) (q164:List Nat) (i:Nat):Nat :=
  q149 q164 (min i (sigma.getD i 0))
def q152 (N S Sc RInt:Nat) (sigma:List Nat) (x:List Int)
    (C L:List (List Int)) (q169:List (List Nat)):Bool :=
  let po:=q146 N sigma
  let q163:=q147 po
  let q164:=q148 N sigma
  let nOff:=q163.length
  let nV:=q164.length
  let nv:=nOff+2*nV
  let vs:=(List.range nv).map (fun i=>jVar i (x.getD i 0) 0 nv S)
  let one:=q19 (S:Int) nv
  let jm:=fun a b:Jet=>jMul a b S 0 RInt
  let Kj:=fun i j:Nat=>if i == j then one else vs.getD (q150 sigma q163 i j) default
  let dj:=fun i:Nat=>vs.getD (nOff+q151 sigma q164 i) default
  let sj:=fun i:Nat=>vs.getD (nOff+nV+q151 sigma q164 i) default
  let d2j:=fun w:Nat=>jm (dj w) (dj w)
  let Kdj:=fun i:Nat=>q57 (fun w=>jm (Kj i w) (dj w)) (N-1)
  let q170:=po.map (fun p =>
    let kij:=Kj p.1 p.2
    let f3:=jSub (q21 3 kij) (jm (jm kij kij) kij)
    let kwk:=q57 (fun w=>jm (jm (Kj p.1 w) (d2j w)) (Kj w p.2)) (N-1)
    let term:=jSub (q21 (N:Int) kwk) (jm (Kdj p.1) (Kdj p.2))
    jSub (q21 (N:Int) f3) (q21 8 term))
  let q171:=q164.map (fun v =>
    let Ksj:=q57 (fun w=>jm (Kj v w) (sj w)) (N-1)
    jSub (jm (dj v) Ksj) one)
  let jets:=q170 ++ q171
  let L_get:=fun i w:Nat=>(L.getD i []).getD w 0
  decide (2 ≤ N) && decide (0 < S) && decide (sigma.length == N) &&
  (List.range N).all (fun i =>
    let si:=sigma.getD i 0
    decide (si < N∧sigma.getD si 0 == i)) &&
  decide (nv == po.length+nV) && decide (x.length == nv) &&
  po.all (fun p=>decide (p.1 < N∧p.2 < N)) &&
  q164.all (fun v=>decide (v < N)) &&
  (List.range N).all (fun i=>(List.range N).all (fun j =>
    let c:=q144 sigma i j
    let pi:=q149 po c
    decide (pi < po.length∧po.getD pi (0,0) == c))) &&
  (List.range N).all (fun i=>(List.range N).all (fun j =>
    decide (i=j) ||
    (let c:=q144 sigma i j
     let oi:=q149 q163 c
     decide (oi < nOff∧q163.getD oi (0,0) == c)))) &&
  (List.range N).all (fun i =>
    let m:=min i (sigma.getD i 0)
    let vi:=q149 q164 m
    decide (vi < nV∧q164.getD vi 0 == m)) &&
  q25 nv S Sc 0 RInt C jets &&
  (List.range nOff).all (fun idx =>
    decide ((S:Int) < x.getD idx 0-(RInt:Int)∧x.getD idx 0+(RInt:Int) < 2*(S:Int))) &&
  (List.range (2*nV)).all (fun idx =>
    decide (0 < x.getD (nOff+idx) 0-(RInt:Int))) &&
  (List.range N).all (fun i =>
    let diagLo:Int :=
      let nom:=((List.range N).map (fun w =>
        L_get i w*(if w == i then (S:Int) else x.getD (q150 sigma q163 w i) 0))).foldl (·+·) 0
      let err:=((List.range N).map (fun w =>
        if w == i then 0 else (Int.natAbs (L_get i w):Int)*(RInt:Int))).foldl (·+·) 0
      nom-err
    let offHi:Int:=((List.range N).map (fun j =>
      if j == i then 0 else
      let nom:=((List.range N).map (fun w =>
        L_get i w*(if w == j then (S:Int) else x.getD (q150 sigma q163 w j) 0))).foldl (·+·) 0
      let err:=((List.range N).map (fun w =>
        if w == j then 0 else (Int.natAbs (L_get i w):Int)*(RInt:Int))).foldl (·+·) 0
      (Int.natAbs nom:Int)+err)).foldl (·+·) 0
    decide (offHi < diagLo)) &&
  (List.range N).all (fun u=>(List.range N).all (fun v =>
    decide (v ≤ u) ||
    (let w:=(q169.getD u []).getD (v-u-1) 0
     let gap:Int:=(Int.natAbs (x.getD (q150 sigma q163 u w) 0-x.getD (q150 sigma q163 v w) 0):Int)
     decide (w < N∧w ≠ u∧w ≠ v∧2*(RInt:Int) < gap))))
lemma q153 {m S hInt RInt:Nat} (f:Nat→Jet) (g:Nat→ℝ→(Fin m→ℝ)→ℝ) :
    ∀ k,(∀ i ≤ k,q56 S hInt RInt (f i) (g i)) →
    q56 S hInt RInt (q57 f k) (fun δ u=>∑ i ∈ Finset.range (k+1),g i δ u)
  | 0,hf=>by simpa [q57] using hf 0 (le_refl 0)
  | k+1,hf=>by
    have h:=q31 (q153 f g k fun i hi=>hf i (Nat.le_succ_of_le hi)) (hf (k+1) (le_refl _))
    exact h.congr_fn fun δ u=>(Finset.sum_range_succ (fun i=>g i δ u) (k+1)).symm
lemma q154 {α : Type*} [AddCommMonoid α] (n:Nat) (f:Nat→α) :
    ((List.range n).map f).foldl (·+·) 0=∑ i:Fin n,f i.1:=by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.foldl_append,List.map_singleton,
      List.foldl_cons,List.foldl_nil,Finset.sum_range_succ,ih]
lemma q155 (i j:Nat):q142 (j,i)=q142 (i,j):=by
  dsimp [q142]
  by_cases h:j ≤ i <;> by_cases h2:i ≤ j
  · have:i=j:=by omega
    subst this;simp
  · simp [h,h2]
  · simp [h,h2]
  · omega
lemma q156 (sigma:List Nat) (i j:Nat) :
    q144 sigma j i=q144 sigma i j:=by
  dsimp [q144]
  rw [q155 i j,q155 (sigma.getD i 0) (sigma.getD j 0)]
lemma q157 {N:Nat} (sigma:List Nat)
    (hinv : ∀ k < N,sigma.getD (sigma.getD k 0) 0=k)
    {i j:Nat} (hi:i < N) (hj:j < N) :
    q144 sigma (sigma.getD i 0) (sigma.getD j 0)=q144 sigma i j:=by
  dsimp [q144]
  rw [hinv i hi,hinv j hj]
  set p1:=q142 (i,j)
  set p2:=q142 (sigma.getD i 0,sigma.getD j 0)
  rcases Nat.lt_trichotomy p1.1 p2.1 with h1 | h1 | h1
  · rw [if_pos (by simp [q143,h1]),if_neg (by simp [q143];omega)]
  · rcases Nat.lt_trichotomy p1.2 p2.2 with h2 | h2 | h2
    · rw [if_pos (by simp [q143,h1,h2]),if_neg (by simp [q143];omega)]
    · have hp:p1=p2:=Prod.ext h1 h2;rw [hp]
    · rw [if_neg (by simp [q143];omega),if_pos (by simp [q143,h1,h2])]
  · rw [if_neg (by simp [q143];omega),if_pos (by simp [q143,h1])]
lemma q158 {α : Type*} [Inhabited α] (xs ys:List α) (i:Nat) (hi:i < xs.length) :
    (xs ++ ys).getD i default=xs.getD i default:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
lemma q159 {α : Type*} [Inhabited α] (xs ys:List α) (i:Nat) (hi:xs.length ≤ i) :
    (xs ++ ys).getD i default=ys.getD (i-xs.length) default:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right hi]
lemma q160 {α : Type*} [Inhabited α] (f:Nat→α) (n i:Nat) (hi:i < n) :
    ((List.range n).map f).getD i default=f i:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi];rfl
lemma q161 {α β : Type*} [Inhabited α] [Inhabited β] (xs:List α) (f : α→β) (i:Nat) (hi:i < xs.length) :
    (xs.map f).getD i default=f (xs.getD i default):=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
lemma q162 (N S Sc RInt:Nat) (sigma:List Nat) (x:List Int)
    (C L:List (List Int)) (q169:List (List Nat))
    (hcert:q152 N S Sc RInt sigma x C L q169=true) :
    ∃ K:ShapeMatrix (N-1),
      HasRegularMorley K∧NoReflection K:=by
  dsimp only [q152] at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN,hS⟩,hsigLen⟩,hsigInv⟩,hnv_eq⟩,hxLen⟩,
    hpo_bnd⟩,hvo_bnd⟩,hpo_cov⟩,hoff_cov⟩,hvo_cov⟩,hban⟩,hoff_bnd⟩,hv_bnd⟩,hsdd⟩,hwit⟩
  simp only [decide_eq_true_eq] at hN hS hnv_eq
  simp only [beq_iff_eq] at hsigLen hxLen
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,beq_iff_eq] at hsigInv hsigLen hnv_eq hvo_cov hoff_bnd hv_bnd
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hsdd
  have hpo_bnd' : ∀ p ∈ q146 N sigma,p.1 < N∧p.2 < N:=by
    simpa [List.all_eq_true,decide_eq_true_eq] using hpo_bnd
  have hvo_bnd' : ∀ v ∈ q148 N sigma,v < N:=by
    simpa [List.all_eq_true,decide_eq_true_eq] using hvo_bnd
  have hpo_cov' : ∀ i < N,∀ j < N,
      q149 (q146 N sigma) (q144 sigma i j) < (q146 N sigma).length ∧
      (q146 N sigma).getD (q149 (q146 N sigma) (q144 sigma i j)) (0,0)=q144 sigma i j:=by
    intro i hi j hj
    have h:=List.all_eq_true.mp (List.all_eq_true.mp hpo_cov i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    simpa [decide_eq_true_eq,beq_iff_eq] using h
  have hoff_cov' : ∀ i < N,∀ j < N,i=j ∨
      (q149 (q147 (q146 N sigma)) (q144 sigma i j) < (q147 (q146 N sigma)).length ∧
       (q147 (q146 N sigma)).getD (q149 (q147 (q146 N sigma)) (q144 sigma i j)) (0,0)=q144 sigma i j):=by
    intro i hi j hj
    have h:=List.all_eq_true.mp (List.all_eq_true.mp hoff_cov i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
    simpa [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] using h
  have hwit' : ∀ u < N,∀ v < N,v ≤ u ∨
      let w:=(q169.getD u []).getD (v-u-1) 0
      w < N∧w ≠ u∧w ≠ v ∧
      2*(RInt:Int) < (Int.natAbs (x.getD (q150 sigma (q147 (q146 N sigma)) u w) 0 -
        x.getD (q150 sigma (q147 (q146 N sigma)) v w) 0):Int):=by
    intro u hu v hv
    have h:=List.all_eq_true.mp (List.all_eq_true.mp hwit u (List.mem_range.mpr hu)) v (List.mem_range.mpr hv)
    simpa [Bool.or_eq_true,decide_eq_true_eq] using h
  have hSR:(0:ℝ) < (S:ℝ):=Nat.cast_pos.mpr hS
  have hNpos:0 < N:=by omega
  have hN1:N-1+1=N:=by omega
  let po:=q146 N sigma
  let q163:=q147 po
  let q164:=q148 N sigma
  let nOff:=q163.length
  let nV:=q164.length
  let nv:=nOff+2*nV
  let vs:=(List.range nv).map (fun i=>jVar i (x.getD i 0) 0 nv S)
  let one:=q19 (S:Int) nv
  let jm:=fun a b:Jet=>jMul a b S 0 RInt
  let Kj:=fun i j:Nat=>if i == j then one else vs.getD (q150 sigma q163 i j) default
  let dj:=fun i:Nat=>vs.getD (nOff+q151 sigma q164 i) default
  let sj:=fun i:Nat=>vs.getD (nOff+nV+q151 sigma q164 i) default
  let d2j:=fun w:Nat=>jm (dj w) (dj w)
  let Kdj:=fun i:Nat=>q57 (fun w=>jm (Kj i w) (dj w)) (N-1)
  let q170:=po.map (fun p =>
    let kij:=Kj p.1 p.2
    let f3:=jSub (q21 3 kij) (jm (jm kij kij) kij)
    let kwk:=q57 (fun w=>jm (jm (Kj p.1 w) (d2j w)) (Kj w p.2)) (N-1)
    let term:=jSub (q21 (N:Int) kwk) (jm (Kdj p.1) (Kdj p.2))
    jSub (q21 (N:Int) f3) (q21 8 term))
  let q171:=q164.map (fun v =>
    let Ksj:=q57 (fun w=>jm (Kj v w) (sj w)) (N-1)
    jSub (jm (dj v) Ksj) one)
  let jets:=q170 ++ q171
  have hvs_eq : ∀ i,i < nv→vs.getD i default=jVar i (x.getD i 0) 0 nv S :=
    fun i hi=>q160 _ nv i hi
  let varFn:Nat→ℝ→(Fin nv→ℝ)→ℝ:=fun i _ u =>
    if hi:i < nv then (x.getD i 0:ℝ)/S+u ⟨i,hi⟩ else 0
  let K_fn:Nat→Nat→ℝ→(Fin nv→ℝ)→ℝ:=fun i j d u =>
    if i=j then 1 else varFn (q150 sigma q163 i j) d u
  let d_fn:Nat→ℝ→(Fin nv→ℝ)→ℝ:=fun i d u =>
    varFn (nOff+q151 sigma q164 i) d u
  let s_fn:Nat→ℝ→(Fin nv→ℝ)→ℝ:=fun i d u =>
    varFn (nOff+nV+q151 sigma q164 i) d u
  have hnOff_def:nOff=(q147 (q146 N sigma)).length:=rfl
  have hnV_def:nV=(q148 N sigma).length:=rfl
  have hpo_len:po.length+nV=nv:=by dsimp [nv,po,nOff,nV,q163,q164];exact hnv_eq.symm
  have hvK : ∀ i < N,∀ j < N,q56 S 0 RInt (Kj i j) (K_fn i j):=by
    intro i hi j hj
    dsimp [Kj]
    by_cases hij:i=j
    · rw [if_pos (beq_iff_eq.mpr hij)]
      exact (q26 (m:=nv) (S:=S) (hInt:=0) (RInt:=RInt) (S:Int)).congr_fn fun _ _=>by
        dsimp [K_fn];rw [if_pos hij,Int.cast_natCast,div_self hSR.ne']
    · rw [if_neg (mt beq_iff_eq.mp hij)]
      have hoi:=(hoff_cov' i hi j hj).resolve_left hij
      have hlt:q150 sigma q163 i j < nv:=by
        have h1:=hoi.1;dsimp [q150,nv,nOff,nV,q163,po];omega
      rw [hvs_eq _ hlt]
      exact (q28 (m:=nv) (hInt:=0) (RInt:=RInt) hS ⟨q150 sigma q163 i j,hlt⟩ (x.getD (q150 sigma q163 i j) 0) 0).congr_fn fun _ _=>by
        dsimp [K_fn,varFn];rw [if_neg hij,dif_pos hlt];simp
  have hvd : ∀ i < N,q56 S 0 RInt (dj i) (d_fn i):=by
    intro i hi
    have hvi:=hvo_cov i hi
    have hlt:nOff+q151 sigma q164 i < nv:=by
      have h1:=hvi.1;dsimp [q151,nv,nOff,nV,q164];omega
    dsimp [dj];rw [hvs_eq _ hlt]
    exact (q28 (m:=nv) (hInt:=0) (RInt:=RInt) hS ⟨_,hlt⟩ _ 0).congr_fn fun _ _=>by
      dsimp [d_fn,varFn];rw [dif_pos hlt];simp
  have hvs : ∀ i < N,q56 S 0 RInt (sj i) (s_fn i):=by
    intro i hi
    have hvi:=hvo_cov i hi
    have hlt:nOff+nV+q151 sigma q164 i < nv:=by
      have h1:=hvi.1;dsimp [q151,nv,nOff,nV,q164];omega
    dsimp [sj];rw [hvs_eq _ hlt]
    exact (q28 (m:=nv) (hInt:=0) (RInt:=RInt) hS ⟨_,hlt⟩ _ 0).congr_fn fun _ _=>by
      dsimp [s_fn,varFn];rw [dif_pos hlt];simp
  let F:ℝ→(Fin nv→ℝ)→(Fin nv→ℝ):=fun d u idx =>
    if _:idx.1 < po.length then
      let p:=po.getD idx.1 (0,0)
      let kij:=K_fn p.1 p.2 d u
      let kwk:=∑ w:Fin N,K_fn p.1 w.1 d u*(d_fn w.1 d u*d_fn w.1 d u)*K_fn w.1 p.2 d u
      let kdi:=∑ w:Fin N,K_fn p.1 w.1 d u*d_fn w.1 d u
      let kdj:=∑ w:Fin N,K_fn p.2 w.1 d u*d_fn w.1 d u
      (N:ℝ)*(3*kij-kij*kij*kij)-8*((N:ℝ)*kwk-kdi*kdj)
    else
      let v:=q164.getD (idx.1-po.length) 0
      let ksv:=∑ w:Fin N,K_fn v w.1 d u*s_fn w.1 d u
      d_fn v d u*ksv-1
  have hvalid : ∀ idx:Fin nv,q56 S 0 RInt (jets.getD idx.1 default) (fun d u=>F d u idx):=by
    intro idx
    have hvOne:q56 S 0 RInt one (fun _ _=>1) :=
      (q26 (m:=nv) (S:=S) (hInt:=0) (RInt:=RInt) (S:Int)).congr_fn fun _ _=>by
        rw [Int.cast_natCast,div_self hSR.ne']
    have hv_Kd : ∀ i < N,q56 S 0 RInt (Kdj i) (fun d u=>∑ w:Fin N,K_fn i w.1 d u*d_fn w.1 d u):=by
      intro i hi
      exact (q153 _ (fun w d u=>K_fn i w d u*d_fn w d u) (N-1) fun w hw =>
        q36 hS (hvK i hi w (by omega)) (hvd w (by omega))).congr_fn fun d u=>by
        rw [hN1,← Fin.sum_univ_eq_sum_range (fun w=>K_fn i w d u*d_fn w d u) N]
    by_cases hlt:idx.1 < po.length
    · have hjlen:q170.length=po.length:=List.length_map _
      rw [q158 q170 q171 idx.1 (by omega),q161 po _ idx.1 hlt]
      set p:=po.getD idx.1 (0,0)
      have hp_mem:p ∈ po:=by
        dsimp [p];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]
        exact List.getElem_mem hlt
      have hp_bnd:=hpo_bnd' p hp_mem
      have hk12:=hvK p.1 hp_bnd.1 p.2 hp_bnd.2
      have hf3:=q32 (q33 3 hk12) (q36 hS (q36 hS hk12 hk12) hk12)
      have hv_kwk:=q153 _ (fun w d u=>K_fn p.1 w d u*(d_fn w d u*d_fn w d u)*K_fn w p.2 d u)
        (N-1) fun w hw =>
        q36 hS (q36 hS (hvK p.1 hp_bnd.1 w (by omega)) (q36 hS (hvd w (by omega)) (hvd w (by omega))))
          (hvK w (by omega) p.2 hp_bnd.2)
      have hv_term:=q32 (q33 (N:Int) hv_kwk) (q36 hS (hv_Kd p.1 hp_bnd.1) (hv_Kd p.2 hp_bnd.2))
      have hv_res:=q32 (q33 (N:Int) hf3) (q33 8 hv_term)
      exact hv_res.congr_fn fun d u=>by
        dsimp only [F];rw [dif_pos hlt]
        simp only [← Fin.sum_univ_eq_sum_range,hN1,Int.cast_natCast,Int.cast_ofNat];try ring
    · have hlt_v:idx.1-po.length < q164.length:=by omega
      rw [q159 q170 q171 idx.1 (by simp [q170];omega)]
      simp only [q170,List.length_map]
      rw [q161 q164 _ (idx.1-po.length) hlt_v]
      set v:=q164.getD (idx.1-po.length) 0
      have hv_mem:v ∈ q164:=by
        dsimp [v];rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt_v]
        exact List.getElem_mem hlt_v
      have hv_bnd':=hvo_bnd' v hv_mem
      have hv_Ks:=q153 _ (fun w d u=>K_fn v w d u*s_fn w d u) (N-1) fun w hw =>
        q36 hS (hvK v hv_bnd' w (by omega)) (hvs w (by omega))
      have hv_res:=q32 (q36 hS (hvd v hv_bnd') hv_Ks) hvOne
      exact hv_res.congr_fn fun d u=>by
        dsimp only [F];rw [dif_neg hlt]
        congr 1;congr 1
        rw [hN1,← Fin.sum_univ_eq_sum_range (fun w=>K_fn v w d u*s_fn w d u) N]
  have h0δ : |(0:ℝ)| ≤ (0:Nat)/(S:ℝ):=by simp
  obtain ⟨u,hu,huF⟩:=q40 S Sc 0 RInt C jets F hban hvalid 0 h0δ
  let e:Fin (N-1+1) ≃ Fin N:=finCongr hN1
  let K:Matrix (Fin N) (Fin N) ℝ:=fun i j=>K_fn i.1 j.1 0 u
  let d:Fin N→ℝ:=fun i=>d_fn i.1 0 u
  let Svec:Fin N→ℝ:=fun i=>s_fn i.1 0 u
  let σfn:Fin N→Fin N:=fun i=>⟨sigma.getD i.1 0,(hsigInv i.1 i.2).1⟩
  have hσ_inv:Function.Involutive σfn:=fun i=>Fin.ext (hsigInv i.1 i.2).2
  let σ : Equiv.Perm (Fin N):=hσ_inv.toPerm
  have hσσ : ∀ x:Fin N,σ (σ x)=x:=fun x=>Fin.ext (hsigInv x.1 x.2).2
  have hK_symm : ∀ i j:Fin N,K i j=K j i:=by
    intro i j
    dsimp [K,K_fn]
    by_cases hij:i=j
    · subst hij;rfl
    · have hij1:i.1 ≠ j.1:=fun h=>hij (Fin.ext h)
      rw [if_neg hij1,if_neg (Ne.symm hij1)]
      dsimp [q150];rw [q156]
  have hK_diag : ∀ i:Fin N,K i i=1:=fun i=>by dsimp [K,K_fn];rw [if_pos rfl]
  have hK_σ : ∀ i j:Fin N,K (σ i) (σ j)=K i j:=by
    intro i j
    dsimp [K,K_fn]
    by_cases hij:i=j
    · subst hij;rw [if_pos rfl,if_pos rfl]
    · have hne1:i.1 ≠ j.1:=fun h=>hij (Fin.ext h)
      have hne2:(σ i).1 ≠ (σ j).1:=fun h=>hij (σ.injective (Fin.ext h))
      rw [if_neg hne2,if_neg hne1]
      dsimp [q150]
      change varFn (q149 q163 (q144 sigma (sigma.getD i.1 0) (sigma.getD j.1 0))) 0 u =
        varFn (q149 q163 (q144 sigma i.1 j.1)) 0 u
      rw [q157 sigma (fun k hk=>(hsigInv k hk).2) i.2 j.2]
  have hd_σ : ∀ i:Fin N,d (σ i)=d i:=by
    intro i
    dsimp [d,d_fn,q151]
    have hsi:sigma.getD (σ i).1 0=i.1:=(hsigInv i.1 i.2).2
    change varFn (nOff+q149 q164 (min (sigma.getD i.1 0) (sigma.getD (σ i).1 0))) 0 u =
      varFn (nOff+q149 q164 (min i.1 (sigma.getD i.1 0))) 0 u
    rw [hsi,min_comm]
  have hs_σ : ∀ i:Fin N,Svec (σ i)=Svec i:=by
    intro i
    dsimp [Svec,s_fn,q151]
    have hsi:sigma.getD (σ i).1 0=i.1:=(hsigInv i.1 i.2).2
    change varFn (nOff+nV+q149 q164 (min (sigma.getD i.1 0) (sigma.getD (σ i).1 0))) 0 u =
      varFn (nOff+nV+q149 q164 (min i.1 (sigma.getD i.1 0))) 0 u
    rw [hsi,min_comm]
  have hbox : ∀ idx < nv,
      ((x.getD idx 0-(RInt:Int):Int):ℝ)/S ≤ varFn idx 0 u ∧
      varFn idx 0 u ≤ ((x.getD idx 0+(RInt:Int):Int):ℝ)/S:=by
    intro idx hidx
    have hb:=abs_le.mp (q51 hu ⟨idx,hidx⟩)
    dsimp [varFn];rw [dif_pos hidx];push_cast
    constructor
    · rw [sub_div];linarith only [hb.1]
    · rw [add_div];linarith only [hb.2]
  have hK_off : ∀ i j:Fin N,i ≠ j→1 < K i j∧K i j < 2:=by
    intro i j hij
    have hne:i.1 ≠ j.1:=fun h=>hij (Fin.ext h)
    have hoi:=(hoff_cov' i.1 i.2 j.1 j.2).resolve_left hne
    have hidx:q150 sigma q163 i.1 j.1 < nOff:=hoi.1
    have hbx:=hbox (q150 sigma q163 i.1 j.1) (by dsimp [q150,nv,nOff,nV,q163] at hidx ⊢;omega)
    have hbn:=hoff_bnd (q150 sigma q163 i.1 j.1) hidx
    have h1:(1:ℝ) < ((x.getD (q150 sigma q163 i.1 j.1) 0-(RInt:Int):Int):ℝ)/S :=
      (one_lt_div hSR).mpr (by exact_mod_cast hbn.1)
    have h2:((x.getD (q150 sigma q163 i.1 j.1) 0+(RInt:Int):Int):ℝ)/S < 2 :=
      (div_lt_iff₀ hSR).mpr (by exact_mod_cast hbn.2)
    dsimp [K,K_fn];rw [if_neg hne]
    exact ⟨lt_of_lt_of_le h1 hbx.1,lt_of_le_of_lt hbx.2 h2⟩
  have hd_pos : ∀ i:Fin N,0 < d i:=by
    intro i
    have hvi:=hvo_cov i.1 i.2
    have hidx:q151 sigma q164 i.1 < 2*nV:=by
      have h1:=hvi.1;dsimp [q151,nV,q164];omega
    have hbx:=(hbox (nOff+q151 sigma q164 i.1) (by dsimp [nv,nV] at hidx ⊢;omega)).1
    have hbn:=hv_bnd (q151 sigma q164 i.1) hidx
    have h1:(0:ℝ) < ((x.getD (nOff+q151 sigma q164 i.1) 0-(RInt:Int):Int):ℝ)/S :=
      div_pos (by exact_mod_cast hbn) hSR
    exact lt_of_lt_of_le h1 hbx
  have hS_pos : ∀ i:Fin N,0 < Svec i:=by
    intro i
    have hvi:=hvo_cov i.1 i.2
    have hidx:nV+q151 sigma q164 i.1 < 2*nV:=by
      have h1:=hvi.1;dsimp [q151,nV,q164];omega
    have hbx:=(hbox (nOff+nV+q151 sigma q164 i.1) (by dsimp [nv,nV] at hidx ⊢;omega)).1
    have hbn:=hv_bnd (nV+q151 sigma q164 i.1) hidx
    have hbn' : 0 < x.getD (nOff+nV+q151 sigma q164 i.1) 0-(RInt:Int):=by
      rwa [show nOff+(nV+q151 sigma q164 i.1)=nOff+nV+q151 sigma q164 i.1 by omega] at hbn
    have h1:(0:ℝ) < ((x.getD (nOff+nV+q151 sigma q164 i.1) 0-(RInt:Int):Int):ℝ)/S :=
      div_pos (by exact_mod_cast hbn') hSR
    exact lt_of_lt_of_le h1 hbx
  have hgram_step : ∀ a b:Fin N,
      ((N:ℝ)*(3*K a b-K a b*K a b*K a b)-8*((N:ℝ)*(∑ w:Fin N,K a w*(d w*d w)*K w b) -
        (∑ w:Fin N,K a w*d w)*(∑ w:Fin N,K b w*d w))=0) →
      (3*K a b-K a b ^ 3)/2 =
        4*(∑ p:Fin N,d p ^ 2*K a p*K p b -
          (∑ p:Fin N,d p*K a p)*(∑ q:Fin N,d q*K q b)/(Fintype.card (Fin N):ℝ)):=by
    intro a b heq
    have h1 : ∑ w:Fin N,K a w*(d w*d w)*K w b=∑ p:Fin N,d p ^ 2*K a p*K p b :=
      Finset.sum_congr rfl fun w _=>by ring
    have h2 : ∑ w:Fin N,K a w*d w=∑ p:Fin N,d p*K a p :=
      Finset.sum_congr rfl fun w _=>by ring
    have h3 : ∑ w:Fin N,K b w*d w=∑ q:Fin N,d q*K q b :=
      Finset.sum_congr rfl fun w _=>by rw [hK_symm w b,mul_comm]
    rw [← h1,← h2,← h3,Fintype.card_fin]
    have hNR:(0:ℝ) < (N:ℝ):=Nat.cast_pos.mpr hNpos
    have hdiv:=congrArg (fun z=>z/(2*(N:ℝ))) heq
    simp only [zero_div] at hdiv
    field_simp [hNR.ne'] at hdiv ⊢
    linear_combination hdiv
  have hgram_swap : ∀ a b:Fin N,
      ((3*K a b-K a b ^ 3)/2 =
        4*(∑ p:Fin N,d p ^ 2*K a p*K p b -
          (∑ p:Fin N,d p*K a p)*(∑ q:Fin N,d q*K q b)/(Fintype.card (Fin N):ℝ))) →
      (3*K b a-K b a ^ 3)/2 =
        4*(∑ p:Fin N,d p ^ 2*K b p*K p a -
          (∑ p:Fin N,d p*K b p)*(∑ q:Fin N,d q*K q a)/(Fintype.card (Fin N):ℝ)):=by
    intro a b hab
    rw [hK_symm b a,hab]
    congr 1;congr 1
    · refine Finset.sum_congr rfl fun p _=>?_;rw [hK_symm b p,hK_symm p a];ring
    · rw [show (∑ p,d p*K b p)=(∑ q,d q*K q b) from Finset.sum_congr rfl fun p _=>by rw [hK_symm b p],
          show (∑ q,d q*K q a)=(∑ p,d p*K a p) from Finset.sum_congr rfl fun q _=>by rw [hK_symm q a],mul_comm]
  have hgram_sig : ∀ a b:Fin N,
      ((3*K (σ a) (σ b)-K (σ a) (σ b) ^ 3)/2 =
        4*(∑ p:Fin N,d p ^ 2*K (σ a) p*K p (σ b) -
          (∑ p:Fin N,d p*K (σ a) p)*(∑ q:Fin N,d q*K q (σ b))/(Fintype.card (Fin N):ℝ))) →
      (3*K a b-K a b ^ 3)/2 =
        4*(∑ p:Fin N,d p ^ 2*K a p*K p b -
          (∑ p:Fin N,d p*K a p)*(∑ q:Fin N,d q*K q b)/(Fintype.card (Fin N):ℝ)):=by
    intro a b hab
    rw [← hK_σ a b,hab]
    congr 1;congr 1
    · rw [Fintype.sum_equiv σ (fun p=>d p ^ 2*K (σ a) p*K p (σ b)) (fun p=>d p ^ 2*K a p*K p b)
        fun w=>by rw [hd_σ w,← hK_σ (σ a) w,hσσ a,← hK_σ w (σ b),hσσ b]]
    · rw [Fintype.sum_equiv σ (fun p=>d p*K (σ a) p) (fun p=>d p*K a p)
          fun w=>by rw [hd_σ w,← hK_σ (σ a) w,hσσ a],
          Fintype.sum_equiv σ (fun q=>d q*K q (σ b)) (fun q=>d q*K q b)
          fun w=>by rw [hd_σ w,← hK_σ w (σ b),hσσ b]]
  have hgram : ∀ a b:Fin N,(3*K a b-K a b ^ 3)/2 =
      4*(∑ p:Fin N,d p ^ 2*K a p*K p b -
        (∑ p:Fin N,d p*K a p)*(∑ q:Fin N,d q*K q b)/(Fintype.card (Fin N):ℝ)):=by
    intro a b
    let c:=q144 sigma a.1 b.1
    let pi:=q149 po c
    have hcov:=hpo_cov' a.1 a.2 b.1 b.2
    have hpi:pi < po.length:=hcov.1
    have hpeq:po.getD pi (0,0)=c:=hcov.2
    have hp_mem:c ∈ po:=by
      rw [← hpeq,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hpi]
      exact List.getElem_mem hpi
    have hc_bnd:=hpo_bnd' c hp_mem
    let c1:Fin N:=⟨c.1,hc_bnd.1⟩
    let c2:Fin N:=⟨c.2,hc_bnd.2⟩
    have hFz:=congr_fun huF ⟨pi,by dsimp [po] at hpi ⊢;omega⟩
    dsimp only [F] at hFz;rw [dif_pos hpi,hpeq] at hFz
    have hgc:(3*K c1 c2-K c1 c2 ^ 3)/2 =
        4*(∑ p:Fin N,d p ^ 2*K c1 p*K p c2 -
          (∑ p:Fin N,d p*K c1 p)*(∑ q:Fin N,d q*K q c2)/(Fintype.card (Fin N):ℝ)) :=
      hgram_step c1 c2 hFz
    have hdisj:c=q142 (a.1,b.1)∨c=q142 (sigma.getD a.1 0,sigma.getD b.1 0):=by
      dsimp [c,q144];split_ifs <;> tauto
    rcases hdisj with h1 | h2
    · dsimp [q142] at h1
      by_cases hab:a.1 ≤ b.1
      · rw [if_pos hab] at h1
        have ha1:c1=a:=Fin.ext (by dsimp [c1];rw [h1])
        have hb1:c2=b:=Fin.ext (by dsimp [c2];rw [h1])
        rwa [ha1,hb1] at hgc
      · rw [if_neg hab] at h1
        have ha1:c1=b:=Fin.ext (by dsimp [c1];rw [h1])
        have hb1:c2=a:=Fin.ext (by dsimp [c2];rw [h1])
        rw [ha1,hb1] at hgc
        exact hgram_swap b a hgc
    · dsimp [q142] at h2
      by_cases hab:sigma.getD a.1 0 ≤ sigma.getD b.1 0
      · rw [if_pos hab] at h2
        have ha1:c1=σ a:=Fin.ext (by dsimp [c1];rw [h2];rfl)
        have hb1:c2=σ b:=Fin.ext (by dsimp [c2];rw [h2];rfl)
        rw [ha1,hb1] at hgc
        exact hgram_sig a b hgc
      · rw [if_neg hab] at h2
        have ha1:c1=σ b:=Fin.ext (by dsimp [c1];rw [h2];rfl)
        have hb1:c2=σ a:=Fin.ext (by dsimp [c2];rw [h2];rfl)
        rw [ha1,hb1] at hgc
        exact hgram_sig a b (hgram_swap (σ b) (σ a) hgc)
  have hdKS : ∀ i:Fin N,d i*∑ j:Fin N,K i j*Svec j=1:=by
    intro i
    let m:=min i.1 (sigma.getD i.1 0)
    let vi:=q149 q164 m
    have hcov:=hvo_cov i.1 i.2
    have hvi:vi < nV:=hcov.1
    have hveq:q164.getD vi 0=m:=hcov.2
    have hvi_nv:po.length+vi < nv:=by dsimp [nV] at hvi;omega
    have hFz:=congr_fun huF ⟨po.length+vi,hvi_nv⟩
    dsimp only [F] at hFz
    rw [dif_neg (by omega),show po.length+vi-po.length=vi by omega,hveq] at hFz
    have hm_bnd:m < N:=by
      dsimp [m];exact lt_of_le_of_lt (min_le_left _ _) i.2
    let mf:Fin N:=⟨m,hm_bnd⟩
    have hKS_m:d mf*∑ j:Fin N,K mf j*Svec j=1:=sub_eq_zero.mp hFz
    by_cases hle:i.1 ≤ sigma.getD i.1 0
    · have hm_eq:mf=i:=Fin.ext (by dsimp [mf,m];exact min_eq_left hle)
      rwa [hm_eq] at hKS_m
    · have hm_eq:mf=σ i:=Fin.ext (by dsimp [mf,m];exact min_eq_right (le_of_not_ge hle))
      rw [hm_eq,hd_σ i,Fintype.sum_equiv σ (fun j=>K (σ i) j*Svec j) (fun j=>K i j*Svec j)
        fun w=>by rw [← hK_σ (σ i) w,hσσ i,hs_σ w]] at hKS_m
      exact hKS_m
  have hinv:IsUnit K:=by
    let L_mat:Matrix (Fin N) (Fin N) ℝ:=fun i j=>((L.getD i.1 []).getD j.1 0:ℝ)
    refine q3 (L:=L_mat) (K:=K) fun i=>?_
    have hi_sdd:=hsdd i.1 i.2
    have hbound : ∀ j:Fin N,
        let nom:Int:=((List.range N).map (fun w =>
          (L.getD i.1 []).getD w 0*(if w == j.1 then (S:Int) else x.getD (q150 sigma q163 w j.1) 0))).foldl (·+·) 0
        let err:Int:=((List.range N).map (fun w =>
          if w == j.1 then 0 else (Int.natAbs ((L.getD i.1 []).getD w 0):Int)*(RInt:Int))).foldl (·+·) 0
        |(L_mat*K) i j-(nom:ℝ)/S| ≤ (err:ℝ)/S:=by
      intro j nom err
      have hnom:(nom:ℝ)=∑ w:Fin N,L_mat i w *
          ((if w.1=j.1 then (S:ℝ) else (x.getD (q150 sigma q163 w.1 j.1) 0:ℝ))):=by
        dsimp [nom]
        rw [q154 N _]
        push_cast
        refine Finset.sum_congr rfl fun w _=>?_
        by_cases hwj:w.1=j.1
        · simp [hwj,L_mat]
        · simp [hwj,mt beq_iff_eq.mp hwj,L_mat]
      have herr:(err:ℝ)=∑ w:Fin N,
          (if w.1=j.1 then 0 else |L_mat i w| * (RInt:ℝ)):=by
        dsimp [err]
        rw [q154 N _]
        push_cast
        refine Finset.sum_congr rfl fun w _=>?_
        by_cases hwj:w.1=j.1
        · simp [hwj]
        · simp [hwj,mt beq_iff_eq.mp hwj,L_mat,q0]
      have hdiff:(L_mat*K) i j-(nom:ℝ)/S =
          ∑ w:Fin N,(if w.1=j.1 then 0 else
            L_mat i w*(K w j-(x.getD (q150 sigma q163 w.1 j.1) 0:ℝ)/S)):=by
        rw [Matrix.mul_apply,hnom,Finset.sum_div,← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _=>?_
        by_cases hwj:w.1=j.1
        · have:w=j:=Fin.ext hwj
          subst this;simp [hK_diag,hSR.ne']
        · rw [if_neg hwj,if_neg hwj];ring
      rw [hdiff,herr,Finset.sum_div]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _=>?_)
      by_cases hwj:w.1=j.1
      · simp [hwj]
      · rw [if_neg hwj,if_neg hwj,abs_mul]
        have hlt:q150 sigma q163 w.1 j.1 < nOff:=((hoff_cov' w.1 w.2 j.1 j.2).resolve_left hwj).1
        have hlt_nv:q150 sigma q163 w.1 j.1 < nv:=by dsimp [nv];omega
        have hKu:K w j-(x.getD (q150 sigma q163 w.1 j.1) 0:ℝ)/S=u ⟨q150 sigma q163 w.1 j.1,hlt_nv⟩:=by
          dsimp [K,K_fn,varFn];rw [if_neg hwj,dif_pos hlt_nv];ring
        rw [hKu,mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (q51 hu ⟨_,hlt_nv⟩) (abs_nonneg _)
    have hdiag_ge:((((List.range N).map (fun w =>
        (L.getD i.1 []).getD w 0*(if w == i.1 then (S:Int) else x.getD (q150 sigma q163 w i.1) 0))).foldl (·+·) 0 -
        ((List.range N).map (fun w =>
          if w == i.1 then 0 else (Int.natAbs ((L.getD i.1 []).getD w 0):Int)*(RInt:Int))).foldl (·+·) 0:Int):ℝ)/S ≤
        (L_mat*K) i i:=by
      have hb:=abs_sub_le_iff.mp (hbound i)
      rw [Int.cast_sub,sub_div];linarith only [hb.2]
    have hoff_le : ∑ j ∈ Finset.univ.erase i,|(L_mat*K) i j| ≤
        ((((List.range N).map (fun j =>
          if j == i.1 then 0 else
          (Int.natAbs (((List.range N).map (fun w =>
            (L.getD i.1 []).getD w 0*(if w == j then (S:Int) else x.getD (q150 sigma q163 w j) 0))).foldl (·+·) 0):Int) +
          ((List.range N).map (fun w =>
            if w == j then 0 else (Int.natAbs ((L.getD i.1 []).getD w 0):Int)*(RInt:Int))).foldl (·+·) 0)).foldl (·+·) 0:Int):ℝ)/S:=by
      rw [q154 N _]
      push_cast
      rw [Finset.sum_div,← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [beq_self_eq_true,↓reduceIte,Int.cast_zero,zero_div,zero_add]
      refine Finset.sum_le_sum fun j hj=>?_
      have hji:j ≠ i:=(Finset.mem_erase.mp hj).1
      have hji1:j.1 ≠ i.1:=fun h=>hji (Fin.ext h)
      rw [if_neg (mt beq_iff_eq.mp hji1)]
      let nom_j:Int:=((List.range N).map (fun w =>
        (L.getD i.1 []).getD w 0*(if w == j.1 then (S:Int) else x.getD (q150 sigma q163 w j.1) 0))).foldl (·+·) 0
      let err_j:Int:=((List.range N).map (fun w =>
        if w == j.1 then 0 else (Int.natAbs ((L.getD i.1 []).getD w 0):Int)*(RInt:Int))).foldl (·+·) 0
      have hb_abs : |(L_mat*K) i j| ≤ (|(nom_j:ℝ)| + (err_j:ℝ))/S:=by
        rw [add_div]
        have h1:=abs_add_le ((L_mat*K) i j-(nom_j:ℝ)/S) ((nom_j:ℝ)/S)
        simp only [sub_add_cancel] at h1
        rw [abs_div,abs_of_pos hSR] at h1
        have hb':=hbound j
        dsimp only at hb'
        linarith only [hb',h1]
      exact le_trans hb_abs (by dsimp [nom_j,err_j];push_cast;exact le_rfl)
    have hlt_r:((((List.range N).map (fun j =>
        if j == i.1 then 0 else
        (Int.natAbs (((List.range N).map (fun w =>
          (L.getD i.1 []).getD w 0*(if w == j then (S:Int) else x.getD (q150 sigma q163 w j) 0))).foldl (·+·) 0):Int) +
        ((List.range N).map (fun w =>
          if w == j then 0 else (Int.natAbs ((L.getD i.1 []).getD w 0):Int)*(RInt:Int))).foldl (·+·) 0)).foldl (·+·) 0:Int):ℝ)/S <
        ((((List.range N).map (fun w =>
          (L.getD i.1 []).getD w 0*(if w == i.1 then (S:Int) else x.getD (q150 sigma q163 w i.1) 0))).foldl (·+·) 0 -
          ((List.range N).map (fun w =>
            if w == i.1 then 0 else (Int.natAbs ((L.getD i.1 []).getD w 0):Int)*(RInt:Int))).foldl (·+·) 0:Int):ℝ)/S :=
      div_lt_div_of_pos_right (by exact_mod_cast hi_sdd) hSR
    exact lt_of_le_of_lt hoff_le (lt_of_lt_of_le hlt_r hdiag_ge)
  have hcard_ne:(Fintype.card (Fin N):ℝ) ≠ 0:=by rw [Fintype.card_fin];exact Nat.cast_ne_zero.mpr hNpos.ne'
  have hnoRefl : ∀ u0 v0:Fin N,u0 ≠ v0→∃ w0:Fin N,w0 ≠ u0∧w0 ≠ v0∧K u0 w0 ≠ K v0 w0:=by
    have hlt_case : ∀ u0 v0:Fin N,u0.1 < v0.1→∃ w0:Fin N,w0 ≠ u0∧w0 ≠ v0∧K u0 w0 ≠ K v0 w0:=by
      intro u0 v0 huv
      let w:=(q169.getD u0.1 []).getD (v0.1-u0.1-1) 0
      have hw:=(hwit' u0.1 u0.2 v0.1 v0.2).resolve_left (by omega)
      rcases hw with ⟨hwN,hwu,hwv,hgap⟩
      let w0:Fin N:=⟨w,hwN⟩
      refine ⟨w0,fun h=>hwu (congrArg Fin.val h),fun h=>hwv (congrArg Fin.val h),?_⟩
      have h1:q150 sigma q163 u0.1 w < nOff:=((hoff_cov' u0.1 u0.2 w hwN).resolve_left hwu.symm).1
      have h2:q150 sigma q163 v0.1 w < nOff:=((hoff_cov' v0.1 v0.2 w hwN).resolve_left hwv.symm).1
      have h1_nv:q150 sigma q163 u0.1 w < nv:=by dsimp [nv];omega
      have h2_nv:q150 sigma q163 v0.1 w < nv:=by dsimp [nv];omega
      have hk1:K u0 w0=(x.getD (q150 sigma q163 u0.1 w) 0:ℝ)/S+u ⟨_,h1_nv⟩:=by
        dsimp [K,K_fn,varFn,w0];rw [if_neg hwu.symm,dif_pos h1_nv]
      have hk2:K v0 w0=(x.getD (q150 sigma q163 v0.1 w) 0:ℝ)/S+u ⟨_,h2_nv⟩:=by
        dsimp [K,K_fn,varFn,w0];rw [if_neg hwv.symm,dif_pos h2_nv]
      have hu1:=q51 hu ⟨q150 sigma q163 u0.1 w,h1_nv⟩
      have hu2:=q51 hu ⟨q150 sigma q163 v0.1 w,h2_nv⟩
      have hgap_r:(2*(RInt:ℝ))/S < |(x.getD (q150 sigma q163 u0.1 w) 0:ℝ) -
          (x.getD (q150 sigma q163 v0.1 w) 0:ℝ)| / S:=by
        apply div_lt_div_of_pos_right _ hSR
        rw [← Int.cast_sub,← q0]
        exact_mod_cast hgap
      intro heq
      have hsub:=congrArg (fun z=>z-K v0 w0) heq
      rw [sub_self,hk1,hk2] at hsub
      have hdiff_abs : |(x.getD (q150 sigma q163 u0.1 w) 0:ℝ) -
          (x.getD (q150 sigma q163 v0.1 w) 0:ℝ)| / S =
          |u ⟨q150 sigma q163 v0.1 w,h2_nv⟩-u ⟨q150 sigma q163 u0.1 w,h1_nv⟩| := by
        rw [← abs_of_pos hSR,← abs_div,sub_div]
        congr 1;linarith only [hsub]
      have htri : |u ⟨q150 sigma q163 v0.1 w,h2_nv⟩-u ⟨q150 sigma q163 u0.1 w,h1_nv⟩| ≤
          (2*(RInt:ℝ))/S:=by
        have:=abs_sub (u ⟨q150 sigma q163 v0.1 w,h2_nv⟩) (u ⟨q150 sigma q163 u0.1 w,h1_nv⟩)
        rw [mul_div_assoc];linarith only [hu1,hu2,this]
      rw [hdiff_abs] at hgap_r;linarith only [hgap_r,htri]
    intro u0 v0 huv
    rcases lt_trichotomy u0.1 v0.1 with hlt | heq | hgt
    · exact hlt_case u0 v0 hlt
    · exact absurd (Fin.ext heq) huv
    · obtain ⟨w0,hwv,hwu,hne⟩:=hlt_case v0 u0 hgt
      exact ⟨w0,hwu,hwv,hne.symm⟩
  refine ⟨fun i j=>K (e i) (e j),?_,?_⟩
  · refine q41 e K d Svec
      hK_symm hK_diag hK_off hd_pos hS_pos
      (fun v hv=>by
        rcases hinv.exists_left_inv with ⟨L',hL'⟩
        have h:=congrArg (fun M=>M.mulVec v) hL'
        rw [← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero,Matrix.one_mulVec] at h
        exact h.symm)
      hgram (q55 K d Svec hgram hdKS hcard_ne)
  · exact q42 e K hnoRefl
end FamilyInvolution
lemma qLAp {α:Type*} (p:α→Bool) (xs ys:List α) (hx:xs.all p=true) (hy:ys.all p=true):(xs++ys).all p=true:=by simp [List.all_append,hx,hy]
def qcI0:Nat×List Nat×List Int×List (List Int)×List (List Int)×List (List Nat):=(7,[0,2,1,4,3,6,5],[524783945543004,522640079537088,524089018635126,522498474650024,510338976893980,453425161912749,493648540989450,475782579694646,493015563148963,441271250849419,467754748790366,427968135943197,194312517261336,190030113721369,184442278879856,182252283338869,77250496819734,54881986203663,23306932827607,10550390560639],[[-19,-57,-12,72,37,30,20,-109,59,-70,98,2,-95,42,-4,-24,0,0,0,0],[-42,39,-78,70,91,-8,3,-128,29,-85,62,31,-51,87,-24,-27,0,0,0,0],[-60,111,-114,55,69,26,-63,-192,135,-212,238,-17,-103,217,-141,21,0,0,0,0],[63,-5,-17,-64,-110,-49,9,134,29,69,-50,-7,-14,-20,-5,11,0,0,0,0],[48,-11,52,-106,-57,-15,-31,109,-84,135,-172,14,142,-83,36,1,0,0,0,0],[11,-75,239,-179,-52,-104,10,339,-248,356,-390,-3,212,-333,165,36,0,0,0,0],[28,54,-37,-58,-109,15,-52,192,-80,-11,-22,-41,38,14,-71,119,0,0,0,0],[12,84,-72,-31,-138,27,-92,234,-11,-101,6,-74,143,9,-52,39,0,0,0,0],[25,-27,167,-175,17,-35,76,9,-237,259,-328,-12,366,-222,124,-27,0,0,0,0],[-38,103,50,-107,-79,14,-12,10,-219,183,-96,-18,315,-197,127,-51,0,0,0,0],[-6,45,100,-140,-35,-9,23,59,-187,132,-175,3,255,-238,59,96,0,0,0,0],[-56,143,31,-105,-113,15,-75,243,-46,-150,-5,-67,-54,16,66,147,0,0,0,0],[-15,9,16,5,-4,1,0,2,-15,4,-8,-2,9,-17,11,0,0,0,0,0],[2,-10,25,-18,-34,-2,5,58,-17,38,-37,-7,11,-42,20,4,0,0,0,0],[-8,-14,69,-44,3,-26,20,49,-85,104,-126,17,87,-94,60,-12,0,0,0,0],[-19,41,-15,-3,-32,10,-27,31,0,-31,27,-21,19,15,-25,29,0,0,0,0],[-31,0,-78,131,93,39,7,-222,124,-176,206,10,-165,149,-58,-31,-1249,675,508,347],[58,-81,-25,29,-73,17,22,60,114,-17,71,-17,-161,26,-15,-7,330,-1504,840,533],[11,-129,272,-157,133,-128,122,52,-322,453,-530,119,310,-359,267,-110,241,815,-1920,949],[-48,207,-228,78,-91,97,-146,-33,172,-374,388,-104,-95,288,-237,128,163,512,937,-1573]],[[-13798,3648,3648,2662,2662,1798,1798],[3648,-18375,2130,1740,7064,1994,3532],[3648,2130,-18375,7064,1740,3532,1994],[2662,1740,7064,-21908,1780,6730,3097],[2662,7064,1740,1780,-21908,3097,6730],[1798,1994,3532,6730,3097,-24312,8013],[1798,3532,1994,3097,6730,8013,-24312]],[[4,3,5,6,6,5],[3,2,6,3,5],[5,1,6,4],[1,6,4],[3,5],[3],[]])
lemma qIOk0:q152 qcI0.1 281474976710656 1024 281474 qcI0.2.1 qcI0.2.2.1 qcI0.2.2.2.1 qcI0.2.2.2.2.1 qcI0.2.2.2.2.2=true:=by decide +kernel
def qcI1:Nat×List Nat×List Int×List (List Int)×List (List Int)×List (List Nat):=(8,[1,0,3,2,5,4,7,6],[518438825742617,482306361255475,496630038532827,491988045296997,521386680882945,470457715375700,509620307541836,441034216794827,501784718933308,509666846527312,449338831800735,472708449996722,522004549286697,495179906916659,516878128280489,494108791999577,190757993283932,184894867822822,193150280167537,187499751122730,40574011040835,8225804782521,52968206550229,23182910485998],[[-53,-52,60,58,-130,38,103,24,10,-5,-45,-1,-66,-19,54,40,-61,21,10,-12,0,0,0,0],[-16,-18,-66,31,-144,71,259,-93,-55,34,-64,21,64,17,-22,104,-79,-23,26,-68,0,0,0,0],[-7,-21,8,-33,-126,55,208,-59,-72,101,-76,10,-45,44,1,89,-83,4,16,-36,0,0,0,0],[-117,80,-32,-47,99,-31,-77,35,35,24,72,-58,62,-75,57,-138,226,-80,-25,-31,0,0,0,0],[10,14,-6,44,-53,-44,-33,27,11,-25,4,38,-77,6,-3,21,-32,20,45,5,0,0,0,0],[63,-86,220,-79,-307,27,294,-23,103,47,-68,-94,38,-211,-55,150,12,149,-150,-50,0,0,0,0],[1,-12,65,-7,-118,36,92,-53,-2,-5,-49,-30,56,-8,33,59,-68,39,-61,9,0,0,0,0],[-44,-34,-179,34,153,38,221,-125,-29,176,-164,-10,-131,165,-101,80,9,-64,53,-58,0,0,0,0],[-8,-12,-115,65,271,-29,-93,-76,-140,7,-74,64,21,195,-29,-21,-39,-117,96,12,0,0,0,0],[29,-20,-95,62,161,-13,-70,-54,-127,44,-13,-6,-51,173,-35,13,-53,-72,85,18,0,0,0,0],[-68,21,33,-114,172,52,-55,-56,2,-31,2,-97,267,-9,-56,29,-33,-80,15,-8,0,0,0,0],[-5,-5,-3,-71,64,31,12,-20,-37,108,-60,-81,171,-68,-22,44,-23,-4,-49,0,0,0,0,0],[71,10,-45,8,-90,55,-83,16,35,-35,39,79,-82,-15,-51,-52,-24,70,61,3,0,0,0,0],[1,-42,-20,-27,261,-72,-26,-21,-34,-2,15,-8,25,70,-15,-38,-71,-27,-31,44,0,0,0,0],[63,-21,-21,10,33,-5,-68,3,-28,-30,0,20,4,72,-25,30,-48,-54,-5,43,0,0,0,0],[26,0,68,-102,-4,22,-62,34,9,-17,-29,-107,283,-39,20,32,-30,43,-139,-29,0,0,0,0],[-29,8,21,-7,-27,6,37,6,17,8,-1,-17,7,-37,1,1,29,5,-16,-14,0,0,0,0],[-20,1,-28,5,44,10,21,-28,-35,27,-14,2,15,32,-21,7,0,-28,21,-13,0,0,0,0],[-9,6,-8,-10,23,2,-12,0,5,2,11,0,7,-8,-15,-11,20,-1,-1,-3,0,0,0,0],[4,-12,39,-34,0,-3,21,4,22,-5,0,-30,49,-33,-14,12,5,20,-52,7,0,0,0,0],[-77,33,70,28,-194,6,92,53,73,-1,6,-20,-72,-122,73,-9,82,33,-11,-41,-1537,460,616,608],[-41,10,-198,88,187,43,28,-129,-201,105,-76,70,-27,234,-49,28,-68,-149,190,-42,446,-1584,336,832],[25,30,-76,19,72,-15,-151,27,6,-34,59,61,-70,32,-11,-76,29,-9,62,19,624,351,-1253,471],[102,-72,199,-126,-70,-36,19,52,119,-76,11,-102,156,-135,-5,55,-52,126,-232,68,598,843,457,-1814]],[[-18512,1850,3029,1805,4453,2310,4940,1543],[1850,-18512,1805,3029,2310,4453,1543,4940],[3029,1805,-23058,6415,2119,1570,5911,2954],[1805,3029,6415,-23058,1570,2119,2954,5911],[4453,2310,2119,1570,-16675,2917,3283,1738],[2310,4453,1570,2119,2917,-16675,1738,3283],[4940,1543,5911,2954,3283,1738,-21067,1729],[1543,4940,2954,5911,1738,3283,1729,-21067]],[[6,3,7,6,6,2,1],[6,2,7,7,0,3],[6,3,6,3,6],[7,2,7,2],[0,2,3],[2,3],[0],[]])
lemma qIOk1:q152 qcI1.1 281474976710656 1024 281474 qcI1.2.1 qcI1.2.2.1 qcI1.2.2.2.1 qcI1.2.2.2.2.1 qcI1.2.2.2.2.2=true:=by decide +kernel
def qICerts:=[qcI0,qcI1]
lemma qIAllOk:qICerts.all (fun c=>q152 c.1 281474976710656 1024 281474 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2)=true:=by simp [qICerts,qIOk0,qIOk1]
abbrev qTC:=Nat×List Int×List (List Int)
def qcC0:List qTC:=[(9,[6672258526,7445765166,7925949765,8157503545,6600414832],[[1127,-1648,-362,226,509],[187,-171,-384,52,158],[-308,356,125,-243,-96],[-529,580,259,-55,-425],[2101,-3588,-949,739,1550]]),(10,[6373058213,7251805942,7830797330,8162635018,8270909193,5823743556],[[693,-857,-210,20,150,97],[164,-82,-330,-8,73,50],[-107,94,29,-171,-1,5],[-244,167,122,23,-190,-37],[-286,187,151,41,-66,-190],[1178,-1734,-628,142,582,363]]),(11,[6162851939,7071996112,7699198563,8096477683,8289542714,5247972962],[[565,-634,-157,-23,62,102],[160,-43,-302,-31,35,67],[-41,44,-4,-162,4,24],[-147,72,68,21,-136,-23],[-194,79,99,49,-13,-171],[882,-1145,-503,-23,283,430]]),(12,[5997511833,6908345135,7559588623,8000111481,8255709001,8339549631,4784544704],[[498,-524,-125,-37,24,58,35],[157,-17,-281,-42,13,44,27],[-7,33,-19,-160,-2,22,15],[-95,38,38,11,-117,-6,-1],[-139,34,66,41,3,-126,-18],[-153,31,75,51,10,-33,-123],[715,-831,-417,-88,138,268,155]]),(13,[5861774381,6760450654,7421667917,7890360655,8191423769,8338790749,4399746721],[[455,-458,-103,-40,5,33,47],[153,2,-263,-46,-2,27,41],[13,32,-25,-159,-9,15,27],[-62,26,20,2,-110,-1,7],[-102,14,44,31,7,-103,-17],[-120,6,55,45,18,-12,-122],[601,-632,-351,-114,58,168,221]]),(14,[5747501375,6626963190,7289449624,7775874278,8109777514,8305144591,8369476925,4073948587],[[426,-414,-86,-40,-5,18,32,18],[149,17,-248,-47,-10,15,30,17],[25,36,-27,-157,-15,8,21,13],[-41,24,10,-6,-108,-2,9,6],[-77,7,30,21,5,-92,-7,-3],[-95,-6,39,36,19,-3,-99,-13],[-100,-11,42,41,24,1,-24,-95],[516,-496,-299,-122,12,103,156,87]]),(15,[5649592322,6506309039,7164532410,7661356464,8018791541,8250479278,8364452255,3794062528],[[403,-384,-73,-38,-11,9,21,27],[146,28,-234,-47,-16,6,21,28],[33,41,-26,-155,-19,2,16,23],[-26,26,4,-11,-108,-4,8,13],[-58,6,20,13,2,-86,-3,1],[-75,-11,28,28,17,1,-85,-14],[-83,-19,31,35,24,7,-12,-97],[450,-398,-256,-121,-16,60,110,134]])]
lemma qCOk0:qcC0.all (fun c=>q139 c.1 4294967296 8192 866 c.2.1 c.2.2)=true:=by decide +kernel
def qcC1:List qTC:=[(16,[5564569219,6396966189,7047378408,7549391006,7923455454,8182659506,8335185168,8385545642,3550786268],[[386,-362,-62,-35,-14,2,14,20,11],[142,36,-223,-45,-19,0,14,21,12],[38,47,-24,-152,-22,-3,11,18,10],[-15,30,1,-14,-107,-7,5,12,7],[-45,8,14,7,-2,-84,-2,3,3],[-60,-11,20,21,13,2,-77,-8,-3],[-68,-23,23,29,21,9,-5,-83,-10],[-71,-27,24,31,24,12,-3,-19,-79],[397,-325,-221,-116,-32,32,76,101,55]]),(17,[5489933147,6297559257,6937897476,7441363204,7826896022,8106927696,8289562669,8379716699,3337247831],[[372,-345,-53,-32,-15,-2,8,14,18],[139,43,-214,-42,-21,-4,8,16,20],[41,51,-22,-149,-24,-6,6,14,18],[-8,34,0,-16,-107,-9,3,10,14],[-35,12,10,3,-5,-82,-2,4,7],[-49,-8,15,15,9,1,-72,-4,-2],[-56,-23,17,23,18,9,-2,-73,-12],[-60,-30,17,26,22,13,2,-11,-81],[353,-268,-191,-109,-40,13,51,76,88]]),(18,[5423822436,6206881440,6835735726,7337961860,7731071703,8026802215,8233047137,8354894602,8395202904,3148230563],[[361,-332,-46,-30,-15,-4,4,10,14,7],[136,48,-205,-40,-21,-7,4,12,16,9],[43,55,-19,-145,-25,-9,2,10,15,8],[-3,38,-1,-18,-106,-11,0,7,12,7],[-27,16,8,0,-7,-82,-4,3,7,4],[-40,-5,11,11,6,-1,-69,-3,0,1],[-47,-21,12,18,15,8,0,-67,-7,-3],[-50,-30,12,22,20,13,4,-6,-71,-8],[-51,-34,13,23,21,15,6,-5,-15,-67],[317,-224,-167,-101,-45,-1,33,56,70,37]]),(19,[5364812121,6123887752,6740423946,7239465300,7637195997,7944656215,8169453608,8316703864,8389571665,2979690111],[[352,-322,-40,-27,-15,-6,2,7,10,12],[133,51,-198,-37,-21,-9,1,8,12,15],[45,58,-16,-142,-25,-11,-1,7,12,15],[1,42,0,-18,-106,-13,-3,5,10,12],[-22,20,7,-3,-9,-81,-5,2,6,8],[-34,0,9,7,3,-2,-68,-2,1,3],[-40,-17,9,14,11,6,0,-62,-5,-3],[-43,-29,9,18,17,12,5,-3,-64,-11],[-44,-35,9,19,19,15,7,-1,-10,-70],[286,-189,-146,-93,-47,-9,20,41,55,62]]),(20,[5311788019,6047678137,6651455319,7145909426,7546001187,7862093045,8101467122,8269175577,8368542878,8401460555,2828436463],[[344,-314,-36,-24,-15,-7,0,4,8,10,5],[131,54,-192,-34,-21,-10,-2,5,10,12,7],[46,61,-14,-139,-25,-13,-3,4,9,12,7],[4,46,1,-18,-104,-14,-4,3,8,11,6],[-18,25,6,-4,-11,-81,-6,1,5,8,4],[-29,4,8,5,1,-4,-67,-2,2,4,2],[-34,-13,7,11,9,5,-1,-60,-3,-1,0],[-37,-26,6,14,14,10,5,-1,-59,-7,-3],[-38,-34,5,16,17,14,8,1,-6,-63,-7],[-38,-36,5,17,18,15,9,2,-5,-13,-59],[259,-161,-128,-86,-47,-15,10,29,42,50,27]]),(21,[5263863644,5977478286,6568325933,7057188653,7457905794,7780192618,8030988745,8215226196,8336292618,8396313190,2691916450],[[337,-308,-31,-22,-14,-7,-2,3,6,8,9],[129,56,-186,-32,-21,-11,-3,3,7,10,11],[46,63,-11,-136,-24,-13,-5,2,7,10,12],[6,49,2,-17,-103,-15,-6,1,6,9,11],[-15,29,6,-5,-12,-81,-7,-1,4,7,8],[-25,9,7,3,-1,-5,-66,-3,1,4,5],[-30,-9,6,8,6,3,-1,-58,-2,0,1],[-32,-22,5,11,11,8,4,-1,-55,-5,-4],[-33,-32,3,13,14,12,8,2,-4,-57,-9],[-33,-36,3,14,16,14,9,4,-2,-9,-62],[236,-138,-114,-78,-46,-19,3,20,33,41,45]]),(22,[5220323278,5912621346,6490555224,6973117459,7373122690,7699675282,7959369423,8156982826,8295902325,8378389843,8405744425,2568060577],[[332,-303,-28,-20,-13,-8,-3,1,4,6,7,4],[127,57,-182,-30,-20,-11,-5,1,5,8,10,5],[46,65,-9,-133,-24,-14,-6,0,5,8,10,5],[7,51,3,-16,-102,-15,-7,-1,4,7,10,5],[-12,32,7,-5,-12,-81,-8,-2,3,6,8,4],[-22,13,7,2,-3,-6,-66,-4,1,3,5,3],[-26,-5,5,6,4,1,-2,-57,-2,0,2,1],[-28,-19,4,9,9,7,3,-1,-53,-3,-2,-1],[-28,-29,2,11,12,11,7,3,-2,-53,-7,-3],[-28,-35,1,12,14,13,9,5,0,-6,-56,-6],[-28,-37,0,12,15,13,10,5,0,-5,-11,-52],[216,-119,-101,-72,-45,-21,-2,13,25,33,38,20]])]
lemma qCOk1:qcC1.all (fun c=>q139 c.1 4294967296 8192 866 c.2.1 c.2.2)=true:=by decide +kernel
def qcC2:List qTC:=[(23,[5180581779,5852531646,6417695412,6893468256,7291729886,7621012284,7887569956,8096006890,8249666794,8350882001,8401130861,2455172591],[[327,-298,-25,-19,-13,-8,-3,0,3,5,6,7],[125,58,-177,-27,-19,-12,-6,-1,3,6,8,9],[46,66,-7,-130,-23,-14,-7,-1,3,6,9,10],[9,53,4,-16,-101,-16,-8,-2,2,6,8,9],[-11,35,8,-5,-13,-80,-9,-3,1,5,7,8],[-20,17,7,1,-4,-7,-66,-4,0,3,5,6],[-24,0,5,5,3,0,-3,-56,-2,1,2,3],[-25,-15,3,7,7,5,2,-1,-51,-2,-1,0],[-25,-25,1,9,10,9,6,3,-1,-50,-5,-4],[-25,-33,-1,9,12,11,9,5,1,-4,-51,-8],[-24,-37,-2,10,13,13,10,6,2,-3,-8,-55],[198,-103,-90,-66,-43,-23,-6,8,18,26,31,34]]),(24,[5144155495,5796710706,6349334894,6817994755,7213717440,7544501183,7816271804,8033449910,8199308404,8316204274,8385729182,8408803703,2351848299],[[322,-295,-22,-17,-12,-8,-4,-1,2,3,5,6,3],[123,59,-174,-25,-18,-12,-6,-2,2,5,7,8,4],[46,67,-5,-127,-22,-14,-8,-3,2,5,7,8,4],[9,55,5,-15,-99,-16,-9,-3,1,4,7,8,4],[-9,38,8,-5,-13,-80,-10,-4,0,4,6,7,4],[-18,20,8,0,-5,-8,-65,-5,-1,2,4,6,3],[-22,4,6,4,1,-1,-4,-56,-3,0,2,3,2],[-23,-11,3,6,5,4,1,-1,-50,-2,0,1,1],[-22,-22,1,7,8,7,5,2,-1,-48,-3,-3,-1],[-22,-30,-2,8,10,10,8,5,1,-3,-48,-6,-3],[-21,-35,-3,8,11,11,9,6,3,-1,-6,-50,-5],[-21,-37,-3,8,12,12,10,7,3,-1,-5,-10,-47],[182,-90,-80,-60,-41,-23,-9,4,13,21,26,29,15]]),(25,[5110640787,5744725401,6285098372,6746446308,7139018822,7470317931,7745954774,7970163389,8146128186,8276199176,8362034687,8404694170,2256914868],[[318,-292,-20,-15,-11,-7,-4,-1,1,3,4,5,5],[122,59,-170,-23,-17,-11,-7,-3,1,3,5,6,7],[46,67,-3,-125,-21,-14,-8,-4,0,4,6,7,8],[10,57,7,-14,-98,-16,-10,-4,0,3,6,7,8],[-8,41,9,-5,-13,-79,-10,-5,-1,2,5,6,7],[-17,24,8,0,-5,-9,-65,-6,-2,1,4,5,6],[-20,7,6,3,0,-2,-5,-55,-3,0,2,3,4],[-21,-7,3,5,4,2,0,-2,-49,-2,0,1,2],[-20,-18,0,6,7,6,4,2,-1,-46,-2,-2,-1],[-19,-27,-2,6,9,9,7,4,2,-2,-45,-4,-4],[-18,-33,-3,7,10,10,9,6,3,0,-4,-47,-7],[-18,-36,-4,7,10,11,10,7,4,0,-3,-7,-50],[169,-79,-72,-55,-38,-23,-11,0,9,16,21,24,26]]),(26,[5079697878,5696198035,6224645266,6678576577,7067532042,7398553207,7676952097,7906777251,8091113794,8232282938,8331976451,8391346536,8411063255,2169384772],[[315,-289,-18,-14,-11,-7,-4,-2,0,2,3,4,4,2],[121,59,-168,-22,-16,-11,-7,-3,0,2,4,5,6,3],[46,68,-2,-123,-20,-14,-9,-4,-1,2,5,6,7,4],[11,58,8,-13,-97,-16,-10,-5,-1,2,4,6,7,4],[-7,43,10,-5,-12,-78,-11,-6,-2,1,4,6,7,3],[-16,26,9,0,-5,-9,-65,-6,-3,1,3,5,6,3],[-19,11,6,3,-1,-3,-5,-55,-3,-1,2,3,4,2],[-20,-3,3,4,3,1,-1,-2,-49,-2,0,1,2,1],[-19,-15,1,5,6,5,3,1,-1,-45,-2,-1,0,0],[-17,-24,-2,5,7,7,6,4,2,-1,-43,-3,-3,-1],[-16,-30,-4,5,8,9,8,6,3,0,-3,-44,-6,-3],[-15,-34,-5,5,9,10,9,7,4,1,-2,-5,-46,-4],[-15,-36,-5,5,9,10,9,7,5,2,-2,-5,-8,-43],[156,-69,-65,-51,-36,-23,-12,-2,6,12,17,21,23,12]]),(27,[5051038526,5650798040,6167667303,6614148598,6999133936,7329237997,7609489881,7843756480,8035017605,8185550769,8297057395,8370748957,8407404209,2088420382],[[312,-287,-16,-13,-10,-7,-4,-2,0,1,2,3,4,4],[120,59,-165,-20,-15,-11,-7,-4,-1,1,3,4,5,6],[46,68,0,-121,-19,-14,-9,-5,-1,1,4,5,6,7],[11,59,9,-12,-95,-15,-10,-6,-2,1,3,5,6,7],[-7,45,11,-4,-12,-78,-11,-6,-3,1,3,5,6,6],[-15,29,10,0,-6,-9,-64,-7,-3,0,2,4,5,6],[-18,14,7,2,-1,-4,-6,-55,-4,-1,1,3,4,4],[-19,1,4,4,2,1,-1,-3,-48,-2,0,1,2,3],[-18,-11,1,4,5,4,2,1,-1,-44,-2,-1,0,1],[-16,-21,-2,4,6,6,5,3,1,-1,-42,-2,-2,-2],[-15,-28,-4,4,7,8,7,5,3,1,-2,-42,-4,-4],[-13,-33,-5,4,8,9,8,7,4,2,-1,-4,-43,-7],[-13,-35,-6,4,8,9,9,7,5,2,-1,-3,-6,-45],[145,-61,-58,-47,-34,-23,-13,-4,3,9,14,17,19,21]]),(28,[5024416488,5608235054,6113885786,6552937568,6933689840,7262361736,7543715649,7781442434,7978413876,8136853801,8258456247,8344467458,8395741910,8412778676,2013306423],[[309,-286,-15,-12,-9,-7,-4,-2,-1,1,2,3,3,3,2],[119,59,-163,-19,-14,-10,-7,-4,-2,1,2,4,5,5,3],[46,68,1,-119,-18,-13,-9,-5,-2,1,3,4,5,6,3],[11,60,9,-11,-94,-15,-10,-6,-3,0,2,4,5,6,3],[-6,46,11,-4,-12,-77,-11,-7,-3,0,2,4,5,6,3],[-15,31,10,0,-6,-9,-64,-7,-4,-1,1,3,4,5,3],[-18,17,8,2,-2,-4,-6,-55,-4,-2,1,2,3,4,2],[-18,4,5,3,2,0,-2,-3,-48,-2,0,1,2,3,2],[-17,-8,1,4,4,3,2,0,-2,-43,-2,0,1,1,1],[-15,-17,-1,4,5,5,4,3,1,-1,-41,-2,-1,-1,0],[-13,-25,-4,4,6,7,6,5,3,1,-1,-40,-3,-3,-1],[-12,-30,-6,3,7,8,7,6,4,2,0,-3,-41,-5,-3],[-11,-34,-7,3,7,8,8,7,5,3,0,-2,-5,-42,-4],[-11,-35,-7,3,7,9,8,7,5,3,1,-2,-5,-7,-40],[135,-54,-53,-43,-32,-22,-13,-5,1,7,11,14,17,18,9]]),(29,[4999620054,5568253120,6063048825,6494732174,6871060114,7197885257,7479719148,7720083279,7921741002,8086855985,8217102713,8313744168,8377686058,8409513449,1943428324],[[307,-284,-13,-11,-9,-6,-4,-3,-1,0,1,2,3,3,3],[118,58,-161,-17,-14,-10,-7,-4,-2,0,2,3,4,4,5],[46,67,2,-117,-17,-13,-9,-6,-3,0,2,3,4,5,6],[12,60,10,-10,-93,-14,-10,-6,-3,-1,2,3,5,5,6],[-6,48,12,-3,-11,-76,-11,-7,-4,-1,1,3,4,5,6],[-14,33,11,0,-6,-9,-64,-8,-4,-2,1,3,4,5,5],[-17,20,8,2,-2,-5,-7,-54,-5,-2,0,2,3,4,4],[-18,7,5,3,1,-1,-3,-4,-48,-3,-1,1,2,3,3],[-16,-5,2,3,3,2,1,-1,-2,-43,-2,0,1,1,2],[-14,-14,-1,3,4,4,3,2,1,-1,-40,-2,-1,0,0],[-12,-22,-4,3,5,6,5,4,3,1,-1,-39,-2,-2,-2],[-11,-28,-5,3,6,7,7,6,4,2,0,-2,-39,-4,-4],[-9,-32,-7,2,6,8,7,7,5,3,1,-1,-4,-40,-6],[-9,-34,-7,2,6,8,8,7,5,4,1,-1,-3,-6,-42],[126,-48,-48,-39,-30,-21,-13,-6,-1,5,9,12,14,16,17]])]
lemma qCOk2:qcC2.all (fun c=>q139 c.1 4294967296 8192 866 c.2.1 c.2.2)=true:=by decide +kernel
def qcC3:List qTC:=[(30,[4976466134,5530625835,6014928662,6439335014,6811104521,7135750072,7417547633,7659856603,7865333069,8036076613,8173733543,8279570276,8354525419,8399245984,8414111191,1878255018],[[305,-283,-12,-10,-8,-6,-4,-3,-1,0,1,2,2,3,3,1],[117,58,-159,-16,-13,-10,-7,-4,-2,-1,1,2,3,4,4,2],[46,67,3,-116,-16,-12,-9,-6,-3,-1,1,3,4,5,5,3],[12,61,11,-9,-92,-14,-10,-7,-4,-1,1,3,4,5,5,3],[-6,49,13,-3,-11,-75,-11,-7,-4,-2,1,2,4,5,5,3],[-14,35,12,1,-6,-9,-63,-8,-5,-2,0,2,3,4,5,3],[-17,22,9,2,-2,-5,-7,-54,-5,-3,0,1,3,4,4,2],[-17,9,6,3,1,-1,-3,-4,-47,-3,-1,1,2,3,3,2],[-16,-2,3,3,2,1,0,-1,-2,-42,-2,0,1,1,2,1],[-14,-11,0,3,4,3,3,1,0,-1,-39,-1,-1,0,1,0],[-12,-19,-3,2,4,5,4,3,2,1,-1,-37,-2,-1,-1,-1],[-10,-25,-5,2,5,6,6,5,4,2,0,-2,-37,-3,-3,-1],[-8,-30,-7,2,5,7,7,6,5,3,1,-1,-3,-38,-5,-2],[-7,-32,-8,2,6,7,7,7,5,4,2,0,-2,-5,-39,-3],[-7,-33,-8,1,6,7,8,7,6,4,2,0,-2,-4,-7,-37],[118,-43,-44,-36,-28,-20,-13,-7,-2,3,7,10,12,14,15,8]]),(31,[4954795535,5495152276,5969319200,6386562447,6753685114,7075885049,7357217181,7600886348,7809443626,7984922404,8128934802,8242740852,8327298262,8383297767,8411187345,1817325175],[[303,-282,-11,-9,-8,-6,-4,-3,-2,-1,1,1,2,2,3,3],[117,57,-157,-15,-12,-9,-7,-5,-3,-1,1,2,3,3,4,4],[46,67,4,-114,-15,-12,-9,-6,-3,-1,1,2,3,4,4,5],[12,61,12,-8,-91,-14,-10,-7,-4,-2,0,2,3,4,5,5],[-5,50,13,-2,-10,-75,-11,-8,-5,-2,0,2,3,4,5,5],[-14,37,12,1,-5,-9,-63,-8,-5,-3,0,1,3,4,4,5],[-17,24,10,3,-2,-5,-7,-54,-5,-3,-1,1,2,3,4,4],[-17,12,7,3,0,-2,-3,-5,-47,-3,-1,0,1,2,3,3],[-16,1,3,3,2,1,0,-2,-3,-42,-2,-1,1,1,2,2],[-14,-8,0,3,3,3,2,1,0,-2,-39,-1,0,0,1,1],[-11,-16,-3,2,4,4,4,3,2,0,-1,-37,-2,-1,-1,0],[-9,-23,-5,2,4,5,5,4,3,2,0,-1,-36,-2,-2,-2],[-7,-28,-7,1,5,6,6,5,4,3,1,0,-2,-36,-4,-4],[-6,-31,-8,1,5,6,7,6,5,4,2,0,-2,-4,-37,-5],[-5,-32,-8,1,5,7,7,7,6,4,2,1,-1,-3,-5,-38],[111,-39,-40,-34,-27,-20,-13,-8,-3,1,5,8,10,12,13,14]]),(32,[4934469152,5461653556,5926033727,6336244105,6698668102,7018211217,7298721091,7543255587,7754263728,7933711927,8083174035,8203896478,8296845631,8362742050,8402084612,8415166550,1760236078],[[301,-281,-10,-9,-7,-6,-4,-3,-2,-1,0,1,1,2,2,2,1],[116,56,-156,-14,-11,-9,-7,-5,-3,-1,0,1,2,3,3,4,2],[46,66,5,-113,-15,-11,-8,-6,-4,-2,0,1,3,3,4,4,2],[12,61,12,-7,-90,-13,-10,-7,-4,-2,0,1,3,4,4,5,2],[-5,50,14,-2,-10,-74,-11,-8,-5,-3,-1,1,3,4,4,5,2],[-13,38,13,1,-5,-9,-62,-8,-5,-3,-1,1,2,3,4,4,2],[-17,26,10,3,-2,-5,-7,-54,-6,-3,-1,0,2,3,4,4,2],[-17,14,7,3,0,-2,-4,-5,-47,-4,-2,0,1,2,3,3,2],[-16,4,4,3,2,0,-1,-2,-3,-42,-2,-1,0,1,2,2,1],[-14,-6,1,3,3,2,1,0,-1,-2,-38,-2,0,0,1,1,1],[-11,-14,-2,2,3,3,3,2,1,0,-1,-36,-1,-1,0,0,0],[-9,-20,-4,1,4,4,4,4,3,2,0,-1,-35,-2,-2,-1,-1],[-7,-25,-6,1,4,5,5,5,4,3,2,0,-2,-35,-3,-3,-1],[-5,-29,-8,1,4,6,6,6,5,4,2,1,-1,-3,-35,-4,-2],[-4,-31,-9,0,4,6,7,6,5,4,3,1,-1,-2,-4,-36,-3],[-4,-32,-9,0,4,6,7,6,5,4,3,1,-1,-2,-4,-6,-34],[104,-35,-36,-31,-25,-19,-13,-8,-4,0,4,6,9,10,11,12,6]]),(33,[4915364871,5429969926,5884902870,6288222209,6645924993,6962645219,7242036174,7487016220,7699935745,7882694355,8036824980,8163555167,8263852065,8338455375,8387901109,8412538036,1706634566],[[300,-280,-9,-8,-7,-5,-4,-3,-2,-1,0,1,1,2,2,2,2],[116,56,-154,-13,-11,-9,-6,-5,-3,-2,0,1,2,2,3,3,3],[46,66,5,-112,-14,-11,-8,-6,-4,-2,-1,1,2,3,3,4,4],[12,61,13,-6,-89,-13,-10,-7,-5,-3,-1,1,2,3,4,4,4],[-5,51,14,-1,-9,-73,-11,-8,-5,-3,-1,1,2,3,4,4,5],[-13,39,13,2,-5,-9,-62,-8,-6,-3,-1,0,2,3,4,4,4],[-17,28,11,3,-2,-5,-7,-53,-6,-4,-2,0,1,2,3,4,4],[-17,16,8,3,0,-2,-4,-5,-47,-4,-2,-1,1,2,3,3,3],[-16,6,5,3,1,0,-1,-2,-3,-42,-2,-1,0,1,2,2,3],[-14,-3,2,2,2,2,1,0,-1,-2,-38,-2,-1,0,1,1,2],[-11,-11,-1,2,3,3,3,2,1,0,-1,-35,-1,-1,0,0,1],[-9,-18,-4,1,3,4,4,3,2,1,0,-1,-34,-2,-1,-1,-1],[-6,-23,-6,1,3,5,5,4,4,3,1,0,-1,-33,-2,-2,-2],[-5,-27,-7,0,4,5,5,5,4,3,2,1,-1,-2,-34,-3,-3],[-3,-30,-8,0,4,5,6,6,5,4,3,1,0,-2,-3,-34,-5],[-3,-31,-9,0,4,6,6,6,5,4,3,2,0,-2,-3,-5,-36],[98,-31,-33,-29,-23,-18,-13,-8,-4,-1,2,5,7,9,10,11,11]]),(34,[4897375032,5399958305,5845772764,6242350795,6595333259,6909101795,7187127457,7432196375,7646563996,7832063957,7990186690,8122137060,8228877016,8311157180,8369540011,8404416340,8416016428,1656209621],[[298,-279,-9,-7,-6,-5,-4,-3,-2,-1,0,0,1,1,2,2,2,1],[115,55,-153,-12,-10,-8,-6,-5,-3,-2,-1,1,1,2,2,3,3,2],[46,65,6,-110,-13,-10,-8,-6,-4,-2,-1,0,2,2,3,3,4,2],[13,61,13,-6,-88,-12,-9,-7,-5,-3,-1,0,2,3,3,4,4,2],[-5,51,15,-1,-9,-73,-10,-8,-5,-3,-1,0,1,2,3,4,4,2],[-13,40,14,2,-5,-9,-62,-8,-6,-4,-2,0,1,2,3,4,4,2],[-17,29,11,3,-2,-5,-7,-53,-6,-4,-2,0,1,2,3,3,4,2],[-17,18,8,3,0,-2,-4,-5,-47,-4,-2,-1,1,2,2,3,3,2],[-16,8,5,3,1,0,-2,-3,-4,-41,-3,-1,0,1,2,2,3,1],[-14,-1,2,3,2,1,0,-1,-1,-2,-38,-2,-1,0,1,1,2,1],[-11,-9,-1,2,3,2,2,1,1,0,-1,-35,-1,-1,0,1,1,0],[-9,-15,-3,1,3,3,3,3,2,1,0,-1,-33,-1,-1,-1,0,0],[-6,-21,-5,0,3,4,4,4,3,2,1,0,-1,-32,-2,-2,-1,-1],[-4,-25,-7,0,3,4,5,5,4,3,2,1,0,-2,-32,-3,-3,-1],[-3,-28,-8,-1,3,5,5,5,5,4,3,2,0,-1,-3,-33,-4,-2],[-2,-30,-9,-1,3,5,6,6,5,4,3,2,1,-1,-2,-4,-34,-3],[-2,-31,-9,-1,3,5,6,6,5,4,3,2,1,-1,-2,-4,-5,-32],[92,-28,-31,-27,-22,-17,-13,-8,-5,-1,1,4,6,7,9,10,10,5]]),(35,[4880404338,5371490180,5808503410,6198494892,6546776649,6857495545,7133951723,7378806093,7594222984,7781971390,7943498455,8079983682,8192379314,8281440535,8347747915,8391723795,8413643726,1608686241],[[297,-279,-8,-7,-6,-5,-4,-3,-2,-1,0,0,1,1,1,2,2,2],[115,54,-152,-11,-10,-8,-6,-5,-3,-2,-1,0,1,2,2,2,3,3],[46,64,7,-109,-12,-10,-8,-6,-4,-3,-1,0,1,2,3,3,3,4],[13,61,14,-5,-87,-12,-9,-7,-5,-3,-1,0,1,2,3,3,4,4],[-5,52,15,0,-8,-72,-10,-8,-5,-3,-2,0,1,2,3,3,4,4],[-13,41,14,2,-4,-8,-61,-8,-6,-4,-2,-1,1,2,3,3,4,4],[-17,31,12,3,-2,-5,-7,-53,-6,-4,-2,-1,1,2,2,3,3,4],[-17,20,9,4,0,-2,-4,-5,-46,-4,-3,-1,0,1,2,3,3,3],[-16,10,6,3,1,-1,-2,-3,-4,-41,-3,-1,0,1,2,2,2,3],[-14,2,3,3,2,1,0,-1,-2,-2,-37,-2,-1,0,1,1,2,2],[-11,-6,0,2,2,2,2,1,0,-1,-1,-35,-1,-1,0,1,1,1],[-9,-13,-3,1,2,3,3,2,2,1,0,-1,-33,-1,-1,0,0,0],[-6,-19,-5,0,3,4,4,3,3,2,1,0,-1,-32,-2,-1,-1,-1],[-4,-23,-7,0,3,4,4,4,4,3,2,1,0,-1,-31,-2,-2,-2],[-2,-26,-8,-1,3,4,5,5,4,4,3,2,1,-1,-2,-31,-3,-3],[-1,-29,-9,-1,3,4,5,5,5,4,3,2,1,-1,-2,-3,-32,-4],[-1,-30,-9,-1,3,5,5,5,5,4,3,2,1,0,-2,-3,-4,-33],[87,-25,-28,-25,-21,-16,-12,-8,-5,-2,1,3,5,6,8,8,9,9]]),(36,[4864368121,5344449815,5772967229,6156529709,6500145275,6807742166,7082460177,7326841702,7542963824,7732532542,7896951523,8037373073,8154736359,8249796206,8323144758,8375227560,8406355131,8416710785,1563820361],[[296,-278,-7,-6,-5,-4,-4,-3,-2,-1,-1,0,1,1,1,1,2,2,1],[115,54,-151,-11,-9,-7,-6,-4,-3,-2,-1,0,1,1,2,2,2,3,1],[46,64,7,-108,-12,-10,-8,-6,-4,-3,-1,0,1,2,2,3,3,3,2],[13,60,14,-4,-86,-11,-9,-7,-5,-3,-2,0,1,2,2,3,3,4,2],[-4,52,16,0,-8,-71,-10,-8,-5,-4,-2,-1,1,2,2,3,3,4,2],[-13,42,15,3,-4,-8,-61,-8,-6,-4,-2,-1,0,1,2,3,3,4,2],[-17,32,12,4,-2,-5,-7,-53,-6,-4,-3,-1,0,1,2,3,3,3,2],[-17,22,10,4,0,-3,-4,-6,-46,-4,-3,-1,0,1,2,2,3,3,2],[-16,12,7,3,1,-1,-2,-3,-4,-41,-3,-2,-1,1,1,2,2,3,1],[-14,4,4,3,2,1,0,-1,-2,-3,-37,-2,-1,0,1,1,2,2,1],[-12,-4,1,2,2,2,1,1,0,-1,-2,-34,-1,-1,0,1,1,1,1],[-9,-11,-2,1,2,2,2,2,1,1,0,-1,-32,-1,-1,0,0,0,0],[-6,-16,-4,0,2,3,3,3,2,2,1,0,-1,-31,-1,-1,-1,-1,0],[-4,-21,-6,0,2,3,4,4,3,3,2,1,0,-1,-30,-2,-2,-2,-1],[-2,-25,-8,-1,2,4,4,4,4,3,3,2,1,-1,-2,-30,-3,-3,-1],[-1,-27,-9,-1,2,4,5,5,5,4,3,2,1,0,-1,-3,-31,-4,-2],[0,-29,-9,-2,2,4,5,5,5,4,3,2,1,0,-1,-2,-4,-32,-2],[1,-29,-10,-2,2,4,5,5,5,4,4,3,1,0,-1,-2,-4,-5,-30],[83,-23,-26,-23,-19,-15,-12,-8,-5,-3,0,2,4,5,7,7,8,9,4]])]
lemma qCOk3:qcC3.all (fun c=>q139 c.1 4294967296 8192 866 c.2.1 c.2.2)=true:=by decide +kernel
def qcC4:List qTC:=[(37,[4849190885,5318732713,5739047767,6116339849,6455335547,6759759316,7032600447,7276289202,7492819261,7683835503,7850698360,7994531764,8116259301,8216631642,8296247366,8355568637,8394932760,8414560309,1521394611],[[295,-278,-7,-6,-5,-4,-3,-3,-2,-1,-1,0,0,1,1,1,1,2,2],[115,53,-150,-10,-9,-7,-6,-4,-3,-2,-1,0,0,1,2,2,2,2,2],[47,63,7,-107,-11,-9,-7,-6,-4,-3,-2,-1,0,1,2,2,3,3,3],[13,60,14,-4,-85,-11,-9,-7,-5,-3,-2,-1,0,1,2,3,3,3,3],[-4,52,16,1,-7,-71,-10,-7,-6,-4,-2,-1,0,1,2,3,3,3,4],[-13,43,15,3,-4,-8,-60,-8,-6,-4,-3,-1,0,1,2,3,3,3,4],[-17,33,13,4,-1,-5,-7,-52,-6,-4,-3,-1,0,1,2,2,3,3,3],[-18,23,10,4,0,-3,-4,-6,-46,-5,-3,-2,0,1,1,2,3,3,3],[-17,14,7,4,1,-1,-2,-3,-4,-41,-3,-2,-1,0,1,2,2,2,3],[-15,6,4,3,2,1,-1,-1,-2,-3,-37,-2,-1,0,1,1,2,2,2],[-12,-2,1,2,2,1,1,0,-1,-1,-2,-34,-1,-1,0,1,1,1,1],[-9,-9,-1,1,2,2,2,1,1,0,0,-1,-32,-1,-1,0,0,1,1],[-7,-14,-4,0,2,3,3,3,2,1,1,0,-1,-30,-1,-1,-1,0,0],[-4,-19,-6,0,2,3,3,3,3,2,2,1,0,-1,-30,-2,-1,-1,-1],[-2,-23,-7,-1,2,3,4,4,4,3,2,2,1,0,-1,-29,-2,-2,-2],[0,-26,-8,-2,2,4,4,4,4,4,3,2,1,0,-1,-2,-30,-3,-3],[1,-28,-9,-2,2,4,5,5,5,4,3,2,2,0,-1,-2,-3,-30,-4],[1,-29,-10,-2,2,4,5,5,5,4,4,3,2,1,-1,-2,-3,-4,-31],[78,-21,-24,-22,-18,-15,-11,-8,-5,-3,-1,1,3,4,6,7,7,8,8]]),(38,[4834805098,5294244290,5706638553,6077818553,6412249992,6713467190,6984318095,7227126892,7443807632,7635946085,7804860015,7951644301,8077205125,8182286076,8267488119,8333284810,8380033700,8407984618,8417285295,1481214751],[[294,-278,-6,-6,-5,-4,-3,-3,-2,-1,-1,0,0,1,1,1,1,1,1,1],[114,52,-149,-9,-8,-7,-5,-4,-3,-2,-1,-1,0,1,1,2,2,2,2,1],[47,62,8,-106,-11,-9,-7,-6,-4,-3,-2,-1,0,1,2,2,2,3,3,1],[14,60,14,-3,-84,-10,-8,-7,-5,-3,-2,-1,0,1,2,2,3,3,3,2],[-4,52,16,1,-7,-70,-9,-7,-6,-4,-2,-1,0,1,2,2,3,3,3,2],[-13,43,15,3,-3,-7,-60,-8,-6,-4,-3,-1,0,1,2,2,3,3,3,2],[-17,34,13,4,-1,-5,-7,-52,-6,-5,-3,-2,-1,1,1,2,3,3,3,2],[-18,25,11,4,0,-2,-4,-6,-46,-5,-3,-2,-1,0,1,2,2,3,3,2],[-17,16,8,4,1,-1,-2,-3,-4,-41,-3,-2,-1,0,1,1,2,2,3,1],[-15,7,5,3,2,0,-1,-2,-2,-3,-37,-2,-1,0,0,1,2,2,2,1],[-12,0,2,2,2,1,1,0,-1,-1,-2,-34,-2,-1,0,1,1,1,2,1],[-10,-7,-1,1,2,2,2,1,1,0,-1,-1,-32,-1,-1,0,0,1,1,0],[-7,-12,-3,0,2,2,2,2,2,1,1,0,-1,-30,-1,-1,0,0,0,0],[-4,-17,-5,0,2,3,3,3,3,2,1,1,0,-1,-29,-1,-1,-1,-1,0],[-2,-21,-7,-1,2,3,4,4,3,3,2,2,1,0,-1,-29,-2,-2,-2,-1],[0,-24,-8,-2,2,3,4,4,4,3,3,2,1,0,-1,-2,-29,-3,-2,-1],[1,-26,-9,-2,1,3,4,4,4,4,3,2,2,1,0,-1,-2,-29,-3,-2],[2,-28,-10,-2,1,3,4,5,4,4,3,3,2,1,0,-1,-2,-3,-30,-2],[2,-28,-10,-2,1,3,4,5,5,4,4,3,2,1,0,-1,-2,-3,-4,-28],[74,-19,-22,-20,-17,-14,-11,-8,-6,-3,-1,1,2,4,5,6,6,7,7,4]]),(39,[4821150158,5270898733,5675642089,6040867001,6370797021,6668788890,6937557743,7179327410,7395935986,7588912219,7759532011,7908860886,8037786329,8147042604,8237229877,8308828916,8362212280,8397652624,8415328595,1443106673],[[293,-277,-6,-5,-5,-4,-3,-2,-2,-1,-1,0,0,0,1,1,1,1,1,1],[114,51,-149,-9,-8,-6,-5,-4,-3,-2,-1,-1,0,1,1,1,2,2,2,2],[47,61,8,-106,-10,-8,-7,-5,-4,-3,-2,-1,0,1,1,2,2,2,3,3],[14,59,15,-3,-84,-10,-8,-6,-5,-4,-2,-1,0,1,1,2,2,3,3,3],[-4,52,16,2,-6,-69,-9,-7,-6,-4,-3,-1,0,1,1,2,2,3,3,3],[-13,44,16,4,-3,-7,-59,-8,-6,-4,-3,-2,-1,0,1,2,2,3,3,3],[-17,35,14,4,-1,-4,-7,-52,-6,-5,-3,-2,-1,0,1,2,2,3,3,3],[-18,26,11,4,0,-2,-4,-6,-46,-5,-3,-2,-1,0,1,2,2,2,3,3],[-17,17,8,4,1,-1,-2,-4,-4,-41,-4,-2,-1,0,1,1,2,2,2,3],[-15,9,6,3,2,0,-1,-2,-3,-3,-37,-2,-1,-1,0,1,1,2,2,2],[-13,2,3,2,2,1,0,0,-1,-2,-2,-34,-2,-1,0,1,1,1,2,2],[-10,-5,0,1,2,2,1,1,0,0,-1,-1,-31,-1,-1,0,0,1,1,1],[-7,-10,-2,1,2,2,2,2,1,1,0,0,-1,-30,-1,-1,0,0,0,0],[-5,-15,-4,0,2,2,3,3,2,2,1,1,0,-1,-29,-1,-1,-1,0,0],[-2,-19,-6,-1,1,3,3,3,3,3,2,1,1,0,-1,-28,-2,-1,-1,-1],[0,-23,-8,-2,1,3,4,4,4,3,3,2,1,0,-1,-1,-28,-2,-2,-2],[1,-25,-9,-2,1,3,4,4,4,4,3,2,2,1,0,-1,-2,-28,-3,-3],[2,-27,-9,-3,1,3,4,4,4,4,3,3,2,1,0,-1,-2,-3,-29,-4],[3,-27,-10,-3,1,3,4,4,4,4,4,3,2,1,0,-1,-2,-3,-4,-29],[70,-17,-20,-19,-16,-13,-11,-8,-6,-3,-2,0,2,3,4,5,6,6,7,7]]),(40,[4808171524,5248618017,5645968947,6005393657,6330890647,6625650648,6892263913,7132859321,7349202557,7542767472,7714789071,7866303520,7998178724,8111137921,8205777968,8282583508,8341937886,8384131391,8409367299,8417765981,1406913847],[[292,-277,-5,-5,-4,-4,-3,-2,-2,-1,-1,0,0,0,1,1,1,1,1,1,1],[114,50,-148,-8,-7,-6,-5,-4,-3,-2,-2,-1,0,0,1,1,1,2,2,2,1],[47,61,8,-105,-9,-8,-7,-5,-4,-3,-2,-1,0,0,1,1,2,2,2,2,1],[14,59,15,-2,-83,-9,-8,-6,-5,-4,-2,-1,-1,0,1,2,2,2,3,3,1],[-4,52,17,2,-6,-69,-9,-7,-5,-4,-3,-2,-1,0,1,2,2,3,3,3,2],[-13,44,16,4,-3,-7,-59,-8,-6,-4,-3,-2,-1,0,1,2,2,3,3,3,2],[-17,35,14,5,-1,-4,-7,-51,-6,-5,-3,-2,-1,0,1,2,2,2,3,3,2],[-18,27,12,5,0,-2,-4,-6,-45,-5,-4,-2,-1,0,1,1,2,2,3,3,1],[-17,18,9,4,1,-1,-2,-4,-4,-40,-4,-2,-1,0,0,1,2,2,2,2,1],[-16,11,6,3,2,0,-1,-2,-3,-3,-37,-3,-2,-1,0,1,1,2,2,2,1],[-13,4,3,3,2,1,0,-1,-1,-2,-2,-33,-2,-1,0,0,1,1,2,2,1],[-10,-3,1,2,2,1,1,1,0,-1,-1,-2,-31,-1,-1,0,0,1,1,1,1],[-8,-8,-2,1,2,2,2,2,1,1,0,-1,-1,-29,-1,-1,0,0,0,1,0],[-5,-13,-4,0,1,2,2,2,2,2,1,1,0,-1,-28,-1,-1,0,0,0,0],[-2,-18,-6,-1,1,2,3,3,3,2,2,1,1,0,-1,-27,-1,-1,-1,-1,0],[0,-21,-7,-2,1,2,3,3,3,3,2,2,1,0,0,-1,-27,-2,-2,-2,-1],[1,-24,-8,-2,1,3,3,4,4,3,3,2,2,1,0,-1,-2,-27,-2,-2,-1],[3,-25,-9,-3,1,3,4,4,4,4,3,3,2,1,0,-1,-1,-2,-28,-3,-2],[3,-27,-10,-3,1,3,4,4,4,4,3,3,2,1,1,0,-1,-2,-3,-28,-2],[4,-27,-10,-3,1,3,4,4,4,4,4,3,2,1,1,0,-1,-2,-3,-4,-27],[67,-16,-19,-18,-15,-13,-10,-8,-6,-4,-2,0,1,2,3,4,5,6,6,6,3]]),(41,[4795819972,5227331037,5617536976,5971313666,6292450191,6583981935,6848381650,7087688354,7303598734,7497533862,7670688938,7824070978,7958527753,8074770201,8173389900,8254872698,8319609312,8367903454,8399977926,8415978947,1372495156],[[291,-277,-5,-5,-4,-3,-3,-2,-2,-1,-1,-1,0,0,0,1,1,1,1,1,1],[114,50,-147,-8,-7,-6,-5,-4,-3,-2,-2,-1,0,0,1,1,1,2,2,2,2],[47,60,9,-104,-9,-8,-6,-5,-4,-3,-2,-1,-1,0,1,1,2,2,2,2,2],[14,58,15,-2,-82,-9,-8,-6,-5,-4,-3,-2,-1,0,1,1,2,2,2,3,3],[-3,52,17,2,-6,-68,-8,-7,-5,-4,-3,-2,-1,0,1,1,2,2,3,3,3],[-13,44,16,4,-3,-7,-59,-7,-6,-4,-3,-2,-1,0,1,1,2,2,3,3,3],[-17,36,14,5,-1,-4,-6,-51,-6,-5,-3,-2,-1,0,1,1,2,2,3,3,3],[-18,28,12,5,1,-2,-4,-6,-45,-5,-4,-2,-1,0,0,1,2,2,2,3,3],[-18,20,9,4,1,-1,-3,-4,-4,-40,-4,-3,-2,-1,0,1,1,2,2,2,2],[-16,12,7,4,2,0,-1,-2,-3,-3,-36,-3,-2,-1,0,1,1,2,2,2,2],[-14,5,4,3,2,1,0,-1,-1,-2,-2,-33,-2,-1,0,0,1,1,1,2,2],[-11,-1,1,2,2,1,1,0,0,-1,-1,-2,-31,-1,-1,0,0,1,1,1,1],[-8,-7,-1,1,2,2,2,1,1,0,0,-1,-1,-29,-1,-1,0,0,1,1,1],[-5,-12,-3,0,1,2,2,2,2,1,1,0,0,-1,-28,-1,-1,0,0,0,0],[-3,-16,-5,-1,1,2,2,3,2,2,2,1,1,0,-1,-27,-1,-1,-1,-1,-1],[-1,-19,-7,-2,1,2,3,3,3,3,2,2,1,1,0,-1,-26,-2,-1,-1,-1],[1,-22,-8,-2,1,2,3,3,3,3,3,2,2,1,0,-1,-1,-26,-2,-2,-2],[3,-24,-9,-3,1,2,3,4,4,3,3,3,2,1,1,0,-1,-2,-27,-3,-3],[4,-26,-9,-3,1,2,3,4,4,4,3,3,2,1,1,0,-1,-2,-3,-27,-3],[4,-26,-10,-3,0,2,3,4,4,4,3,3,2,2,1,0,-1,-2,-3,-3,-28],[64,-14,-18,-16,-14,-12,-10,-8,-6,-4,-2,-1,1,2,3,4,4,5,5,6,6]]),(42,[4784050963,5206972867,5590270587,5938548298,6255399975,6543715494,6805856975,7043778366,7259110622,7453224136,7627275465,7782242857,7918953642,8038105524,8140283266,8225971783,8295566400,8349380822,8387653208,8410550640,8418172175,1339723042],[[290,-276,-5,-4,-4,-3,-3,-2,-2,-1,-1,-1,0,0,0,1,1,1,1,1,1,1],[114,49,-147,-7,-6,-6,-5,-4,-3,-2,-2,-1,-1,0,0,1,1,1,2,2,2,1],[48,59,9,-104,-9,-7,-6,-5,-4,-3,-2,-1,-1,0,1,1,1,2,2,2,2,1],[15,58,15,-2,-82,-9,-7,-6,-5,-4,-3,-2,-1,0,1,1,2,2,2,2,3,1],[-3,52,17,3,-5,-68,-8,-7,-5,-4,-3,-2,-1,0,1,1,2,2,2,3,3,1],[-13,45,16,4,-2,-6,-58,-7,-6,-4,-3,-2,-1,0,0,1,2,2,2,3,3,1],[-17,37,15,5,0,-4,-6,-51,-6,-5,-4,-2,-1,-1,0,1,2,2,2,3,3,1],[-18,29,12,5,1,-2,-4,-5,-45,-5,-4,-3,-2,-1,0,1,1,2,2,2,3,1],[-18,21,10,5,1,-1,-3,-4,-4,-40,-4,-3,-2,-1,0,1,1,2,2,2,2,1],[-16,14,7,4,2,0,-1,-2,-3,-3,-36,-3,-2,-1,0,0,1,1,2,2,2,1],[-14,7,4,3,2,1,0,-1,-2,-2,-3,-33,-2,-1,-1,0,1,1,1,2,2,1],[-11,1,2,2,2,1,1,0,0,-1,-1,-2,-31,-1,-1,0,0,1,1,1,1,1],[-9,-5,0,1,1,1,1,1,1,0,0,-1,-1,-29,-1,-1,0,0,1,1,1,0],[-6,-10,-3,0,1,2,2,2,1,1,1,0,0,-1,-27,-1,-1,0,0,0,0,0],[-3,-14,-4,-1,1,2,2,2,2,2,1,1,0,0,-1,-26,-1,-1,-1,0,0,0],[-1,-18,-6,-2,1,2,3,3,3,2,2,2,1,0,0,-1,-26,-1,-1,-1,-1,0],[1,-21,-7,-2,1,2,3,3,3,3,3,2,2,1,0,0,-1,-26,-2,-2,-2,-1],[3,-23,-8,-3,0,2,3,3,3,3,3,2,2,1,1,0,-1,-2,-26,-2,-2,-1],[4,-24,-9,-3,0,2,3,4,4,4,3,3,2,2,1,0,-1,-1,-2,-26,-3,-2],[5,-25,-10,-3,0,2,3,4,4,4,3,3,2,2,1,0,-1,-1,-2,-3,-27,-2],[5,-26,-10,-3,0,2,3,4,4,4,3,3,2,2,1,0,-1,-1,-2,-3,-4,-25],[61,-13,-16,-15,-14,-11,-9,-7,-6,-4,-2,-1,0,1,2,3,4,4,5,5,5,3]]),(44,[4762102618,5168810284,5538961338,5876674139,6185190737,6467136551,6724671190,6959591708,7173406806,7367391637,7542629122,7700041585,7840415303,7964419740,8072622737,8165502557,8243457440,8306813169,8355828988,8390702138,8411571218,8418518487,1278666751],[[289,-276,-4,-4,-3,-3,-3,-2,-2,-1,-1,-1,0,0,0,0,1,1,1,1,1,1,1],[114,47,-146,-7,-6,-5,-4,-4,-3,-2,-2,-1,-1,0,0,1,1,1,1,1,1,2,1],[48,58,9,-103,-8,-7,-6,-5,-4,-3,-2,-2,-1,0,0,1,1,1,2,2,2,2,1],[15,57,15,-1,-81,-8,-7,-6,-5,-4,-3,-2,-1,-1,0,1,1,1,2,2,2,2,1],[-3,52,17,3,-5,-67,-8,-6,-5,-4,-3,-2,-1,-1,0,1,1,2,2,2,2,2,1],[-12,45,17,5,-2,-6,-57,-7,-6,-4,-3,-2,-2,-1,0,1,1,2,2,2,2,2,1],[-17,38,15,6,0,-4,-6,-50,-6,-5,-4,-3,-2,-1,0,1,1,2,2,2,2,2,1],[-19,30,13,5,1,-2,-4,-5,-44,-5,-4,-3,-2,-1,0,0,1,1,2,2,2,2,1],[-19,23,11,5,2,-1,-2,-4,-5,-40,-4,-3,-2,-1,0,0,1,1,2,2,2,2,1],[-17,16,8,4,2,0,-1,-2,-3,-4,-36,-3,-2,-1,-1,0,1,1,1,2,2,2,1],[-15,9,6,3,2,1,0,-1,-2,-2,-3,-33,-2,-1,-1,0,0,1,1,1,2,2,1],[-12,4,3,2,2,1,0,0,-1,-1,-2,-2,-30,-2,-1,0,0,1,1,1,1,1,1],[-10,-2,1,1,1,1,1,1,0,0,-1,-1,-1,-28,-1,-1,0,0,1,1,1,1,1],[-7,-7,-1,0,1,1,1,1,1,1,0,0,-1,-1,-27,-1,-1,0,0,0,1,1,0],[-4,-11,-3,-1,1,2,2,2,2,1,1,1,0,0,-1,-26,-1,-1,0,0,0,0,0],[-2,-15,-5,-1,1,2,2,2,2,2,2,1,1,0,0,-1,-25,-1,-1,-1,-1,0,0],[1,-18,-6,-2,0,2,2,3,3,2,2,2,1,1,0,0,-1,-25,-1,-1,-1,-1,-1],[2,-20,-8,-3,0,2,2,3,3,3,3,2,2,1,1,0,-1,-1,-24,-2,-2,-2,-1],[4,-22,-9,-3,0,2,3,3,3,3,3,2,2,2,1,0,0,-1,-2,-25,-2,-2,-1],[5,-24,-9,-3,0,2,3,3,3,3,3,3,2,2,1,1,0,-1,-1,-2,-25,-3,-1],[6,-24,-10,-4,0,2,3,3,3,3,3,3,2,2,1,1,0,-1,-1,-2,-3,-25,-2],[6,-25,-10,-4,0,2,3,3,3,3,3,3,2,2,1,1,0,-1,-1,-2,-3,-3,-24],[55,-11,-14,-14,-12,-10,-9,-7,-5,-4,-3,-1,0,1,2,2,3,4,4,4,5,5,2]])]
lemma qCOk4:qcC4.all (fun c=>q139 c.1 4294967296 8192 866 c.2.1 c.2.2)=true:=by decide +kernel
def qCCerts:=qcC0++qcC1++qcC2++qcC3++qcC4
lemma qCAllOk:qCCerts.all (fun c=>q139 c.1 4294967296 8192 866 c.2.1 c.2.2)=true:=(qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ qCOk0 qCOk1) qCOk2) qCOk3) qCOk4)
abbrev qTP:=Nat×Nat×List Int×List (List Int)
def qcR0:List qTP:=[(6,8,[7149950170,7036478512,7583225215,6650432733],[[-4,-20,-74,557],[-3,-80,-39,735],[-4,12,17,-177],[-3,-373,-460,3257]]),(4,13,[7291486092,6849207605,7566779550,6775144742],[[-3,-10,-73,435],[-3,-104,-138,1392],[-3,9,30,-215],[-4,-324,-771,4255]]),(6,9,[7130045375,6953783654,7583529673,6304631434],[[-3,-4,-48,379],[-3,-53,-16,555],[-3,6,9,-116],[-3,-239,-320,2358]]),(6,10,[7121787935,6885944224,7581063209,6032124689],[[-3,1,-36,303],[-3,-42,-8,484],[-3,3,7,-90],[-2,-179,-259,1973]]),(7,9,[7050808737,6930696705,7581721164,5858658212],[[-2,2,-33,311],[-2,-36,-1,390],[-3,3,5,-78],[-2,-172,-206,1765]]),(4,17,[7274313698,6624745853,7561835885,6116761363],[[-2,3,-29,206],[-2,-45,-35,800],[-3,1,10,-94],[-2,-134,-379,2328]]),(8,9,[6984534603,6924916363,7577642877,5513932474],[[-2,4,-27,284],[-2,-28,4,315],[-2,2,3,-61],[-2,-140,-152,1487]]),(5,15,[7195113016,6655823201,7566810667,5659021152],[[-2,4,-23,194],[-2,-32,-6,523],[-2,1,5,-67],[-2,-108,-235,1713]]),(8,10,[6986974777,6870119804,7573153578,5271669813],[[-2,5,-23,249],[-2,-24,5,302],[-2,1,2,-52],[-1,-114,-133,1344]]),(7,12,[7054690832,6770496474,7569372776,5205223395],[[-2,5,-20,212],[-2,-23,4,339],[-2,1,2,-50],[-1,-97,-142,1328]]),(3,29,[7354418433,6360989284,7534965271,6158575820],[[-2,2,-21,141],[-2,-43,-77,1243],[-2,0,11,-91],[-1,-99,-498,2849]])]
lemma qROk0:qcR0.all (fun c=>q84 c.1 c.2.1 4294967296 1024 433 c.2.2.1 c.2.2.2)=true:=by decide +kernel
def qcR1:List qTP:=[(9,10,[6932285393,6875179643,7568336730,4998711350],[[-2,6,-20,240],[-2,-20,6,263],[-2,1,1,-45],[-1,-99,-107,1204]]),(5,19,[7204549242,6508722289,7554572601,5206452235],[[-2,4,-16,150],[-1,-23,0,485],[-2,0,4,-49],[-1,-72,-184,1456]]),(7,14,[7065225904,6686637267,7561507956,4897106201],[[-2,5,-17,182],[-1,-20,6,329],[-2,0,2,-42],[-1,-75,-122,1193]]),(6,17,[7137095550,6572443200,7556065282,4918142204],[[-2,5,-15,158],[-1,-20,5,386],[-2,0,2,-42],[-1,-67,-138,1249]]),(8,13,[7005507249,6734894102,7560407681,4727942443],[[-1,6,-16,191],[-1,-18,6,287],[-2,0,1,-38],[-1,-73,-102,1104]]),(9,12,[6948230765,6785949706,7559630898,4623831602],[[-1,6,-16,202],[-1,-17,7,257],[-2,1,1,-36],[-1,-73,-89,1053]]),(10,11,[6892745423,6838679352,7559234050,4574112989],[[-1,6,-16,216],[-1,-16,6,234],[-2,1,1,-35],[-1,-76,-81,1030]]),(6,19,[7146243014,6509560595,7550038545,4723250526],[[-1,4,-13,144],[-1,-18,5,384],[-2,0,2,-38],[-1,-57,-126,1181]]),(7,17,[7083333366,6582089337,7551238023,4543440094],[[-1,5,-13,155],[-1,-16,6,325],[-1,0,2,-34],[-1,-56,-103,1071]]),(3,41,[7359480346,6109989320,7519709272,5603259983],[[-1,2,-11,92],[-1,-25,-33,1051],[-1,-1,6,-56],[-1,-56,-344,2279]]),(8,16,[7028124500,6628350167,7549726958,4349208744],[[-1,5,-13,161],[-1,-15,7,286],[-1,0,1,-31],[-1,-53,-85,981]])]
lemma qROk1:qcR1.all (fun c=>q84 c.1 c.2.1 4294967296 1024 433 c.2.2.1 c.2.2.2)=true:=by decide +kernel
def qcR2:List qTP:=[(11,12,[6861509078,6810505919,7550896417,4216648721],[[-1,6,-13,201],[-1,-13,6,215],[-1,0,1,-29],[-1,-60,-64,908]]),(9,15,[6975095946,6676326541,7548535068,4212992989],[[-1,5,-12,169],[-1,-14,7,257],[-1,0,1,-29],[-1,-52,-73,922]]),(6,23,[7164110954,6403069616,7539761807,4413427376],[[-1,4,-11,125],[-1,-15,6,385],[-1,0,2,-32],[-1,-44,-110,1090]]),(10,14,[6923595448,6725010936,7547685058,4122571410],[[-1,6,-12,178],[-1,-13,7,234],[-1,0,1,-28],[-1,-52,-65,885]]),(11,13,[6873141560,6774042022,7547177580,4070809461],[[-1,6,-12,189],[-1,-12,6,216],[-1,0,1,-27],[-1,-53,-60,864]]),(7,21,[7106849882,6469415299,7540102787,4197167153],[[-1,4,-11,133],[-1,-14,7,329],[-1,0,1,-28],[-1,-42,-88,974]]),(10,15,[6933720251,6692238843,7544362424,4003966753],[[-1,5,-11,169],[-1,-12,7,235],[-1,0,1,-26],[0,-47,-62,852]]),(8,19,[7049926224,6540340026,7540920648,4065761282],[[-1,5,-11,143],[-1,-13,7,289],[-1,0,1,-27],[0,-42,-75,904]]),(2,79,[7434276698,6613995884,7470954853,7456475963],[[-1,4,19,-79],[0,56,1320,-4336],[-1,-4,-31,116],[0,76,1200,-5882]])]
lemma qROk2:qcR2.all (fun c=>q84 c.1 c.2.1 4294967296 1024 433 c.2.2.1 c.2.2.2)=true:=by decide +kernel
def qRCerts:=qcR0++qcR1++qcR2
lemma qRAllOk:qRCerts.all (fun c=>q84 c.1 c.2.1 4294967296 1024 433 c.2.2.1 c.2.2.2)=true:=(qLAp _ _ _ (qLAp _ _ _ qROk0 qROk1) qROk2)
def qcA0:List qTP:=[(6,7,[7172937054,7137327020,7438418728,7799068770,3294705234],[[-12,724,701,-4600,197],[-11,653,861,-4829,185],[-17,364,411,-2882,284],[-81,-678,-763,5083,-398],[-1,-283,-319,2117,24]]),(4,11,[7124266428,6850386541,7338575328,7927982157,3351705882],[[4,1446,3022,-15367,-219],[7,1697,3833,-18588,-400],[1,1147,2482,-12763,-72],[-71,-1246,-2683,13692,123],[-4,-604,-1301,6635,229]]),(5,9,[7253501898,7128308194,7455239843,7753092430,3274601246],[[-18,375,477,-2753,212],[-15,374,752,-3415,182],[-22,163,264,-1685,260],[-78,-393,-619,3653,-446],[0,-157,-247,1452,3]]),(6,8,[7279885310,7227270115,7475431091,7685445634,3247312074],[[-24,291,249,-1634,178],[-23,226,420,-1867,170],[-29,72,94,-778,209],[-76,-288,-361,2455,-491],[1,-108,-135,913,-8]]),(7,7,[7267018638,7267018638,7478275872,7670202934,3241283011],[[-25,320,207,-1533,165],[-25,207,320,-1533,165],[-30,64,64,-643,195],[-75,-292,-292,2242,-494],[1,-108,-108,822,-9]]),(5,10,[7309471685,7182915669,7472283354,7685457767,3246564237],[[-24,210,249,-1438,176],[-21,197,507,-1976,157],[-27,56,106,-756,200],[-73,-229,-393,2360,-471],[1,-86,-147,879,-7]]),(4,13,[7316942691,7084034531,7457649613,7719063175,3258624804],[[-20,170,325,-1647,186],[-16,206,719,-2639,147],[-23,67,183,-1051,210],[-68,-204,-509,2658,-422],[0,-79,-197,1024,-4]]),(6,9,[7321118731,7257115176,7479500839,7637137326,3227568861],[[-27,189,150,-986,137],[-26,134,324,-1228,131],[-30,25,40,-401,154],[-70,-184,-254,1757,-472],[2,-66,-91,626,-9]]),(5,11,[7337749195,7208888805,7475741179,7648254729,3231253500],[[-26,147,166,-961,143],[-23,132,413,-1441,129],[-29,25,57,-457,159],[-68,-160,-298,1815,-455],[2,-58,-108,654,-8]]),(7,8,[7313534808,7293701759,7480544806,7620279005,3220976521],[[-28,206,122,-902,122],[-27,118,246,-974,120],[-31,19,23,-312,137],[-68,-181,-201,1573,-466],[2,-64,-71,552,-9]]),(3,19,[7263608937,6815638516,7388338205,7837199494,3305658236],[[-8,221,827,-3742,166],[-2,326,1553,-6005,53],[-9,158,665,-3100,199],[-57,-244,-993,4533,-248],[-1,-107,-435,1982,28]]),(6,10,[7344583660,7272384671,7478482215,7608429106,3215715904],[[-27,139,105,-692,109],[-26,93,276,-935,104],[-30,10,20,-253,120],[-64,-132,-199,1397,-441],[2,-46,-70,486,-8]]),(7,9,[7339426493,7306408080,7478359348,7591671739,3209166463],[[-27,150,84,-623,94],[-27,79,210,-729,92],[-30,6,9,-190,104],[-61,-127,-156,1236,-428],[2,-44,-54,424,-7]]),(8,8,[7327017343,7327017343,7478182225,7586864856,3207282437],[[-27,172,77,-639,89],[-27,77,172,-639,89],[-30,6,6,-174,99],[-61,-135,-135,1192,-424],[2,-46,-46,407,-7]])]
lemma qAOk0:qcA0.all (fun c=>q103 c.1 c.2.1 4294967296 32768 1732 c.2.2.1 c.2.2.2)=true:=by decide +kernel
def qcA1:List qTP:=[(5,13,[7367649047,7234589401,7474382158,7606237361,3213757136],[[-26,90,96,-557,101],[-24,76,324,-970,92],[-28,6,24,-235,109],[-59,-96,-206,1282,-407],[2,-34,-72,446,-7]]),(6,11,[7360012509,7281611555,7476276018,7589004460,3207572747],[[-27,109,79,-523,90],[-25,69,246,-763,85],[-29,3,11,-178,97],[-59,-101,-165,1169,-409],[2,-35,-57,401,-7]]),(4,17,[7376273474,7157486670,7467487905,7629181398,3221214242],[[-23,64,113,-577,109],[-20,74,426,-1230,93],[-25,9,45,-313,117],[-55,-80,-251,1359,-377],[1,-28,-90,483,-7]]),(3,23,[7352576127,6958121109,7439989137,7716282179,3253328858],[[-16,63,235,-1072,145],[-11,104,730,-2312,98],[-17,28,159,-799,155],[-51,-87,-419,1962,-320],[0,-34,-163,758,-4]]),(7,10,[7356227972,7313709375,7475450404,7572746462,3201206906],[[-26,116,63,-465,76],[-26,58,188,-589,74],[-29,0,4,-130,82],[-56,-96,-128,1026,-393],[2,-33,-44,347,-6]]),(8,9,[7347583406,7334055819,7474890523,7565958436,3198535362],[[-26,130,56,-463,70],[-26,54,152,-501,69],[-28,0,1,-113,76],[-54,-98,-108,968,-385],[2,-33,-37,326,-6]]),(5,15,[7383612445,7247328722,7471006920,7582405960,3203601863],[[-24,63,65,-378,77],[-22,51,275,-747,70],[-26,0,12,-150,81],[-52,-65,-159,1006,-362],[2,-22,-55,343,-6]]),(4,19,[7388052640,7171871686,7466107612,7608693139,3212541265],[[-22,47,82,-422,89],[-19,54,370,-998,76],[-24,3,29,-222,94],[-50,-58,-203,1116,-346],[2,-21,-71,390,-6]]),(7,11,[7368090474,7318370614,7472621206,7559177932,3195398698],[[-25,93,49,-365,63],[-24,45,171,-497,61],[-27,-2,1,-96,67],[-51,-75,-109,881,-362],[2,-25,-37,295,-5]]),(6,13,[7379265876,7292075055,7471564585,7564032778,3196874817],[[-25,73,51,-338,65],[-23,44,207,-567,61],[-26,-2,4,-106,69],[-50,-66,-123,890,-355],[2,-22,-42,299,-5]]),(8,10,[7361661669,7338257180,7471760758,7551486658,3192360915],[[-25,103,43,-355,56],[-24,41,138,-415,55],[-26,-2,-1,-80,60],[-49,-75,-91,819,-351],[2,-25,-30,272,-5]]),(9,9,[7351994954,7351994954,7471466586,7549148942,3191434362],[[-24,117,40,-371,54],[-24,40,117,-371,54],[-26,-2,-2,-76,58],[-49,-80,-80,800,-348],[2,-27,-27,266,-5]]),(7,12,[7376938090,7321559586,7470059814,7548924940,3190940062],[[-24,77,40,-295,53],[-23,36,158,-432,51],[-25,-3,0,-75,56],[-47,-61,-94,773,-335],[2,-20,-32,257,-5]]),(5,17,[7393621919,7254876956,7467732581,7566829514,3196820613],[[-23,47,47,-278,61],[-21,37,242,-613,56],[-24,-1,7,-108,64],[-46,-48,-130,832,-324],[2,-16,-44,281,-5]])]
lemma qAOk1:qcA1.all (fun c=>q103 c.1 c.2.1 4294967296 32768 1732 c.2.2.1 c.2.2.2)=true:=by decide +kernel
def qcA2:List qTP:=[(3,29,[7386801706,7020524751,7449076947,7655056361,3227601207],[[-17,28,107,-493,96],[-13,48,492,-1351,72],[-18,7,65,-350,101],[-42,-42,-247,1189,-282],[1,-15,-91,434,-5]]),(8,11,[7371938458,7340984793,7468993857,7540817154,3187729904],[[-23,83,34,-282,47],[-23,32,127,-356,46],[-25,-3,-2,-61,50],[-45,-60,-78,711,-322],[2,-20,-26,235,-4]]),(9,10,[7364636570,7354659122,7468461637,7537215168,3186296969],[[-23,93,31,-288,44],[-23,31,107,-312,44],[-24,-3,-3,-55,47],[-44,-62,-68,684,-316],[2,-21,-23,225,-4]]),(7,13,[7383799889,7323852302,7467789769,7540881773,3187393701],[[-23,65,33,-245,46],[-22,30,147,-383,44],[-24,-3,-1,-61,48],[-44,-50,-84,689,-311],[2,-17,-28,228,-4]]),(4,23,[7401660164,7188300457,7462425099,7583388887,3201622232],[[-20,29,51,-265,64],[-17,33,299,-736,55],[-21,0,16,-136,66],[-42,-36,-148,830,-293],[2,-12,-51,285,-5]]),(3,31,[7392514460,7031608306,7449465602,7643429470,3222688875],[[-16,23,89,-413,86],[-12,40,451,-1199,65],[-17,5,53,-292,90],[-40,-35,-219,1060,-268],[1,-13,-80,383,-5]]),(5,19,[7400499045,7259833500,7464881479,7555782676,3191923543],[[-21,37,37,-216,50],[-19,28,217,-522,46],[-22,-2,5,-83,52],[-41,-37,-110,711,-293],[2,-12,-37,238,-4]]),(8,12,[7379782281,7342862400,7466591109,7532600083,3184110145],[[-22,69,28,-231,40],[-21,26,118,-312,39],[-23,-3,-2,-48,42],[-42,-49,-68,629,-297],[2,-16,-23,206,-4]]),(7,14,[7389280667,7325563863,7465788131,7534391766,3184497329],[[-21,55,28,-208,40],[-21,25,138,-345,38],[-23,-3,-1,-50,42],[-41,-42,-75,622,-291],[2,-14,-25,205,-3]]),(9,11,[7374044382,7356389576,7465888813,7528270354,3182383805],[[-21,76,25,-232,37],[-21,24,99,-270,36],[-23,-3,-3,-42,39],[-41,-50,-59,598,-289],[2,-16,-19,196,-3]]),(10,10,[7366429764,7366429764,7465658740,7526918030,3181843126],[[-21,86,24,-244,35],[-21,24,86,-244,35],[-23,-3,-3,-41,38],[-40,-53,-53,588,-287],[2,-18,-18,192,-3]]),(6,17,[7398652578,7301223264,7464243484,7537819689,3185247475],[[-21,41,27,-183,40],[-19,23,162,-384,37],[-21,-3,0,-54,41],[-39,-35,-82,610,-278],[2,-11,-27,201,-3]]),(8,13,[7385970239,7344212424,7464508252,7526064581,3181194183],[[-21,58,23,-194,34],[-20,22,111,-279,33],[-22,-3,-2,-40,36],[-39,-41,-61,564,-276],[2,-13,-20,184,-3]]),(7,15,[7393760759,7326880052,7464021170,7529038126,3182082619],[[-20,48,24,-179,35],[-20,21,130,-314,34],[-21,-3,-1,-43,37],[-38,-36,-68,568,-272],[2,-12,-23,186,-3]])]
lemma qAOk2:qcA2.all (fun c=>q103 c.1 c.2.1 4294967296 32768 1732 c.2.2.1 c.2.2.2)=true:=by decide +kernel
def qcA3:List qTP:=[(9,12,[7381325360,7357573816,7463690221,7521300899,3179292796],[[-20,63,21,-191,31],[-20,20,92,-238,31],[-21,-3,-3,-34,33],[-37,-41,-52,531,-267],[2,-13,-17,173,-3]]),(10,11,[7375300009,7367583281,7463293812,7519115277,3178417281],[[-20,70,19,-197,30],[-20,19,79,-212,29],[-21,-3,-3,-32,31],[-37,-43,-46,516,-262],[2,-14,-15,168,-3]]),(3,37,[7403450532,7053559020,7448874558,7619544583,3212511978],[[-15,14,58,-272,65],[-12,25,364,-907,50],[-16,2,33,-192,67],[-34,-22,-163,805,-232],[1,-8,-58,285,-4]]),(8,14,[7390978477,7345216535,7462695741,7520735699,3178790192],[[-19,50,20,-165,30],[-19,18,104,-252,29],[-20,-3,-2,-33,31],[-36,-34,-55,512,-257],[2,-11,-18,167,-3]]),(6,19,[7404233364,7303554961,7461573515,7530012050,3181682258],[[-19,32,22,-145,33],[-18,18,146,-332,31],[-20,-3,0,-43,34],[-35,-27,-71,528,-250],[2,-9,-23,173,-3]]),(5,23,[7409340684,7265889889,7460386237,7541078784,3185269513],[[-18,24,24,-144,37],[-17,18,181,-406,33],[-19,-2,3,-56,38],[-35,-24,-84,552,-245],[2,-8,-28,183,-3]]),(4,29,[7411982256,7200573664,7457708956,7562648713,3192429484],[[-17,17,31,-161,44],[-15,19,237,-536,38],[-18,-1,9,-84,45],[-34,-21,-106,605,-237],[1,-7,-36,204,-4]]),(9,13,[7387130174,7358416902,7461801781,7515709577,3176783827],[[-19,54,17,-160,27],[-19,16,87,-214,26],[-20,-3,-3,-28,28],[-35,-34,-47,478,-247],[2,-11,-15,155,-2]]),(7,17,[7400647766,7328750066,7461062204,7520711753,3178277340],[[-18,37,18,-137,28],[-18,16,117,-267,27],[-19,-3,-1,-33,29],[-34,-27,-58,483,-242],[2,-9,-19,158,-3]]),(10,12,[7382228733,7368361019,7461288578,7512987745,3175692740],[[-18,59,16,-163,25],[-18,16,74,-188,25],[-19,-3,-3,-26,26],[-34,-35,-41,460,-242],[2,-11,-13,149,-2]]),(11,11,[7376093305,7376093305,7461121429,7512124023,3175345800],[[-18,65,15,-172,25],[-18,15,65,-172,25],[-19,-3,-3,-25,26],[-33,-37,-37,454,-240],[2,-12,-12,147,-2]]),(3,41,[7407941792,7062909679,7448002237,7608970322,3207955087],[[-14,11,46,-219,55],[-11,20,325,-784,43],[-14,1,27,-156,57],[-31,-17,-140,696,-212],[1,-6,-49,245,-4]]),(4,31,[7414182086,7203162513,7456437093,7558007468,3190334528],[[-16,15,27,-141,39],[-14,16,222,-493,34],[-17,-1,8,-75,40],[-32,-18,-97,556,-223],[1,-6,-33,187,-3]]),(5,25,[7412349713,7267860193,7458616703,7535923153,3182894667],[[-17,20,20,-122,32],[-16,15,168,-366,29],[-18,-2,2,-48,33],[-32,-20,-75,498,-227],[1,-6,-25,164,-3]])]
lemma qAOk3:qcA3.all (fun c=>q103 c.1 c.2.1 4294967296 32768 1732 c.2.2.1 c.2.2.2)=true:=by decide +kernel
def qcA4:List qTP:=[(9,14,[7391867548,7359036008,7460167850,7511120049,3174703547],[[-18,46,15,-137,24],[-17,14,81,-194,23],[-19,-3,-2,-24,25],[-32,-29,-42,435,-230],[2,-9,-14,141,-2]]),(8,16,[7398591509,7346583685,7459711870,7512557440,3175050715],[[-18,38,15,-124,24],[-17,13,93,-213,23],[-18,-3,-2,-25,25],[-32,-26,-46,432,-227],[2,-8,-15,140,-2]]),(3,43,[7409704913,7066644051,7447538151,7604671180,3206091011],[[-14,10,42,-199,52],[-11,17,309,-735,40],[-14,1,24,-142,53],[-29,-15,-131,652,-203],[1,-5,-46,229,-4]]),(10,13,[7387792281,7368904318,7459574143,7508042683,3173470202],[[-17,50,13,-137,22],[-17,13,70,-169,22],[-18,-3,-3,-21,23],[-31,-30,-37,415,-224],[2,-10,-12,134,-2]]),(11,12,[7382784589,7376615513,7459287364,7506602652,3172891536],[[-17,55,13,-143,21],[-17,13,61,-153,21],[-18,-3,-3,-20,22],[-31,-31,-33,406,-221],[2,-10,-11,131,-2]]),(7,19,[7405694801,7329995678,7458695406,7514525501,3175407687],[[-17,29,14,-109,24],[-16,12,106,-233,22],[-17,-3,-1,-27,24],[-30,-21,-50,421,-217],[2,-7,-16,137,-2]]),(9,15,[7395807607,7359502147,7458743145,7507282687,3172948934],[[-17,40,13,-119,21],[-16,12,77,-178,20],[-17,-3,-2,-21,22],[-30,-25,-39,399,-216],[2,-8,-13,129,-2]]),(8,17,[7401552714,7347061272,7458473168,7509347751,3173565393],[[-17,34,13,-110,21],[-16,12,88,-197,21],[-17,-3,-2,-22,22],[-30,-22,-43,401,-214],[2,-7,-14,130,-2]]),(6,23,[7411705794,7306434466,7457542947,7519323108,3176710465],[[-16,22,15,-98,24],[-15,12,123,-263,23],[-17,-2,0,-30,25],[-29,-18,-55,417,-208],[1,-6,-18,136,-2]]),(10,14,[7392358699,7369294421,7458095105,7503964841,3171620433],[[-16,43,11,-118,19],[-16,11,66,-154,19],[-17,-3,-2,-18,20],[-29,-25,-34,378,-209],[2,-8,-11,122,-2]]),(3,47,[7412566104,7072789395,7446620584,7597493825,3202962384],[[-13,8,35,-167,45],[-10,14,281,-654,36],[-13,0,20,-121,46],[-27,-12,-115,580,-187],[1,-4,-40,202,-3]]),(11,13,[7388185171,7376969624,7457723307,7502127567,3170882488],[[-16,46,11,-120,18],[-16,11,57,-138,18],[-17,-3,-2,-17,19],[-28,-26,-30,367,-205],[1,-8,-10,118,-2]]),(12,12,[7383137912,7383137912,7457602137,7501538482,3170645526],[[-16,51,10,-127,18],[-16,10,51,-127,18],[-17,-2,-2,-16,19],[-28,-28,-28,363,-203],[1,-9,-9,117,-2]]),(5,29,[7416781010,7270668063,7455761644,7528166093,3179275982],[[-15,15,15,-91,26],[-14,11,146,-307,23],[-15,-2,2,-37,26],[-28,-14,-62,415,-197],[1,-5,-21,137,-2]])]
lemma qAOk4:qcA4.all (fun c=>q103 c.1 c.2.1 4294967296 32768 1732 c.2.2.1 c.2.2.2)=true:=by decide +kernel
def qcA5:List qTP:=[(7,21,[7409552341,7330872209,7456765867,7509742482,3173162244],[[-15,24,12,-89,20],[-15,10,97,-206,19],[-16,-2,-1,-22,21],[-28,-17,-44,373,-197],[1,-6,-14,121,-2]]),(4,37,[7418901799,7208679293,7453331623,7547728406,3185637559],[[-14,10,19,-101,30],[-12,11,187,-398,26],[-14,-1,6,-55,31],[-27,-12,-77,447,-189],[1,-4,-26,149,-3]]),(10,15,[7396174338,7369580667,7456807987,7500542668,3170055615],[[-15,37,10,-102,17],[-15,9,62,-141,17],[-16,-2,-2,-16,18],[-27,-22,-31,348,-195],[1,-7,-10,112,-2]]),(8,19,[7406329748,7347764695,7456377966,7504131643,3171128882],[[-15,27,10,-87,18],[-15,9,80,-173,17],[-16,-2,-2,-18,18],[-27,-18,-37,350,-192],[1,-6,-12,113,-2]]),(9,17,[7401985547,7360140556,7456384158,7501224010,3170148661],[[-15,31,10,-92,17],[-15,9,69,-152,16],[-16,-2,-2,-16,17],[-27,-19,-33,343,-191],[1,-6,-11,110,-2]]),(11,14,[7392636204,7377214905,7456376212,7498424781,3169205934],[[-15,40,9,-103,16],[-15,9,54,-126,16],[-16,-2,-2,-14,17],[-27,-22,-27,335,-190],[1,-7,-9,108,-1]]),(5,31,[7418458981,7271700112,7454597188,7525172244,3177863796],[[-14,13,13,-81,23],[-13,9,137,-284,21],[-15,-2,2,-34,24],[-26,-12,-57,384,-184],[1,-4,-19,126,-2]]),(12,13,[7388422607,7383366890,7456167209,7497420533,3168802245],[[-15,43,9,-107,15],[-15,9,48,-115,15],[-15,-2,-2,-14,16],[-26,-23,-25,329,-188],[1,-7,-8,106,-1]]),(2,79,[7342616867,6579014273,7376615374,7776307385,3270151187],[[-5,9,136,-648,73],[-2,22,517,-1699,30],[-6,7,122,-601,75],[-21,-14,-218,1054,-123],[0,-6,-91,436,-1]])]
lemma qAOk5:qcA5.all (fun c=>q103 c.1 c.2.1 4294967296 32768 1732 c.2.2.1 c.2.2.2)=true:=by decide +kernel
def qACerts:=qcA0++qcA1++qcA2++qcA3++qcA4++qcA5
lemma qAAllOk:qACerts.all (fun c=>q103 c.1 c.2.1 4294967296 32768 1732 c.2.2.1 c.2.2.2)=true:=(qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ qAOk0 qAOk1) qAOk2) qAOk3) qAOk4) qAOk5)
def qcM0:qTP:=(6,8,[120522297648983652,118739587217517733,127449332181940138,118895768601177467,115734126758622647,118701575501395056,126946985647965080,120167077657934625,126476024577633212,124400273556244486,45369446970042292,45277398849714387,45165003498690752,1627261073964465,1055524972160062,436123255839189],[[351,-339,-338,173,26,-120,-1,-16,-434,562,-124,141,-1,0,0,0],[460,-774,-331,485,-1,-67,43,-98,-358,433,-234,322,2,0,0,0],[-64,250,402,-660,-47,23,-23,24,-226,222,-69,57,-7,0,0,0],[40,-453,-2162,2602,328,133,64,-148,1556,-2213,-365,510,-8,0,0,0],[124,-2987,-320,3175,93,-279,369,158,-763,1027,2322,-3055,24,0,0,0],[161,-451,-1106,1127,276,-306,38,-96,541,-392,-266,346,10,0,0,0],[-195,258,-783,668,72,85,-5,-16,1069,-1288,-153,177,-7,0,0,0],[48,-1508,-2,1247,24,-131,267,-205,-504,614,1308,-1308,33,0,0,0],[-208,-1247,465,939,-21,-41,100,94,-366,410,1664,-1915,11,0,0,0],[-291,-1190,-650,2383,134,-81,160,-39,693,-1131,1353,-1863,407,0,0,0],[297,-633,-537,761,59,-132,44,-85,-247,370,-137,206,8,0,0,0],[269,-621,-732,925,83,-116,46,-92,-25,155,-167,240,11,0,0,0],[258,-936,-494,1014,62,-146,74,-74,-301,420,231,-161,28,0,0,0],[40,189,163,-370,-26,3,-23,5,-156,174,-191,205,-12,-9971,6103,4608],[-131,267,-979,790,121,66,-8,-40,1134,-1264,-345,387,3,30455,-35197,5222],[-182,-1502,396,1248,-8,-78,156,48,-431,449,1847,-2023,80,32107,7292,-39201]])
lemma qMOk0:q121 qcM0.1 qcM0.2.1 72057594037927936 32768 72057594 qcM0.2.2.1 qcM0.2.2.2=true:=by decide +kernel
def qcM1:qTP:=(6,10,[119785693620595682,115944522284269075,127391594341384866,118582856671979434,112590974068045984,116058824300949390,127057393090447431,119556480976398710,126402077692610561,124390591645798568,43041626989257241,42994379692294154,42855932219848465,1330860049163531,1002398910426502,229738846727845],[[147,-94,-80,-59,8,-53,-6,8,-218,266,-16,10,-1,0,0,0],[237,-404,-106,193,-10,-14,17,-35,-152,163,-82,109,0,0,0,0],[-27,77,205,-326,-19,-2,-6,6,-153,154,-21,18,-2,0,0,0],[14,-213,-1014,1266,133,136,24,-50,784,-1207,-124,172,-8,0,0,0],[81,-1616,-130,1685,49,-142,162,151,-380,507,1347,-1796,4,0,0,0],[79,-219,-428,413,146,-187,13,-29,198,-93,-82,102,3,0,0,0],[-74,54,-424,392,25,47,3,-10,515,-629,-55,66,-3,0,0,0],[1,-792,78,594,8,-59,134,-106,-244,282,808,-807,15,0,0,0],[-81,-838,215,646,-3,-39,39,61,-225,254,1035,-1164,5,0,0,0],[-123,-786,-343,1416,59,-44,72,-6,329,-606,869,-1194,264,0,0,0],[141,-291,-230,335,28,-62,15,-29,-116,171,-49,70,2,0,0,0],[133,-294,-309,390,34,-50,16,-31,-30,100,-60,82,3,0,0,0],[127,-462,-212,467,29,-70,26,-21,-145,194,154,-118,16,0,0,0],[11,90,75,-163,-9,-2,-7,1,-67,75,-86,90,-5,-8326,5533,3398],[-43,87,-424,346,39,47,-1,-16,473,-517,-145,159,-3,27636,-31046,3866],[-72,-866,167,736,4,-49,61,32,-209,205,1047,-1109,54,30452,6936,-37283]])
lemma qMOk1:q121 qcM1.1 qcM1.2.1 72057594037927936 32768 72057594 qcM1.2.2.1 qcM1.2.2.2=true:=by decide +kernel
def qcM2:qTP:=(7,9,[118603811645678739,116639178950873504,127412925431557385,117042130204292183,114081359714328529,116732489778999539,126979347410421822,118557178557050017,126684805759129107,124540713845407182,42401397586761073,42338889590793253,42280264022885941,1274046432669776,852395429564551,522075955952937],[[145,-67,-130,-25,10,-41,-8,5,-163,198,-50,46,-2,0,0,0],[183,-264,-76,82,-10,-2,13,-33,-101,101,-110,137,-2,0,0,0],[-23,102,154,-302,-12,0,-7,3,-113,113,-61,59,-3,0,0,0],[33,-168,-1014,1196,113,139,24,-56,801,-1191,-165,216,-7,0,0,0],[61,-1260,-137,1369,34,-93,125,144,-264,346,1025,-1423,-3,0,0,0],[50,-111,-430,362,122,-143,10,-29,287,-220,-112,131,3,0,0,0],[-60,81,-463,391,21,49,1,-14,550,-654,-96,109,-3,0,0,0],[18,-582,8,440,8,-41,116,-108,-175,201,536,-511,7,0,0,0],[-63,-636,146,499,0,-26,26,54,-164,183,764,-873,0,0,0,0],[-98,-589,-406,1244,51,-23,55,-8,399,-664,618,-902,236,0,0,0],[124,-240,-215,294,20,-43,15,-30,-83,119,-56,79,1,0,0,0],[117,-240,-296,350,26,-33,16,-32,7,47,-69,91,4,0,0,0],[115,-358,-207,381,21,-48,22,-22,-102,134,79,-39,10,0,0,0],[8,72,67,-135,-7,-1,-6,0,-60,65,-66,70,-5,-7747,4658,3668],[-38,79,-434,360,33,40,1,-18,489,-524,-129,134,7,27905,-31802,4285],[-48,-612,110,516,3,-31,41,35,-154,152,715,-754,29,29263,5706,-34731]])
lemma qMOk2:q121 qcM2.1 qcM2.2.1 72057594037927936 32768 72057594 qcM2.2.2.1 qcM2.2.2.2=true:=by decide +kernel
def qcM3:qTP:=(5,15,[123184562578244867,120889913979898426,124735241812662425,124335232516657582,124825167918826477,121617543371520207,125293012071123154,125767667868763431,126588215941351283,127105889894091035,48532411326019013,48697179032726603,49136804633964864,488988648465816,1391477612011821,3756581057641608],[[-1584,1908,-7441,9627,1186,970,59,-133,8920,-13718,-1415,-26,1585,0,0,0],[-1767,2490,-8608,10795,1273,1378,42,-255,10959,-16753,-2991,1635,1745,0,0,0],[-1574,1405,-7438,10074,1202,917,91,-173,8765,-13514,-1375,-56,1609,0,0,0],[5687,-20113,39852,-33937,-5935,-4399,692,2413,-44306,65212,37818,-37116,-5951,0,0,0],[-5370,30722,-44536,27050,6431,5276,-1289,-3126,48995,-71332,-60224,62260,5076,0,0,0],[2104,-9201,18472,-15058,-2485,-2270,362,1221,-19506,28976,18969,-19229,-2422,0,0,0],[1806,-8734,14113,-9954,-2099,-1699,377,1024,-15542,22976,16884,-17342,-1887,0,0,0],[-3301,13694,-22728,16677,3346,2817,-322,-1953,25713,-37934,-25282,26114,3089,0,0,0],[-3037,11374,-22736,18946,3391,2564,-524,-1354,24875,-36629,-22066,22102,3021,0,0,0],[1244,-253,4967,-7645,-815,-742,-137,-50,-6160,9288,-1062,2137,-858,0,0,0],[-282,503,-813,911,126,170,-5,-20,1223,-1858,-382,249,174,0,0,0],[713,-2360,5565,-5106,-838,-561,73,319,-5964,8822,4739,-4607,-802,0,0,0],[-560,3367,-4215,2111,600,549,-158,-339,4803,-7009,-6340,6690,494,0,0,0],[-949,2141,-5624,5863,862,656,-37,-259,6408,-9570,-3602,3184,930,-12294,9584,2932],[4511,-13613,29390,-27052,-4431,-3405,395,1610,-33050,49044,24628,-23561,-4473,38467,-40335,2501],[-2475,17658,-24217,12662,3456,2724,-868,-2013,25969,-37673,-35877,38020,2635,41555,8832,-48679]])
lemma qMOk3:q121 qcM3.1 qcM3.2.1 72057594037927936 32768 72057594 qcM3.2.2.1 qcM3.2.2.2=true:=by decide +kernel
def qcM4:qTP:=(7,12,[118533263209161873,113832624354894548,127148056836470481,117479939989404316,110956045833773935,113990952374298471,126874198637304000,118518005235786720,126386680780915927,124506404352392391,39884603689482151,39854672113450973,39767195424958663,992970253641025,763204975426403,265092636773862],[[74,-27,-46,-55,6,-25,-4,5,-99,116,-10,6,-1,0,0,0],[122,-200,-48,78,-6,0,8,-15,-56,52,-44,54,-1,0,0,0],[-14,38,95,-174,-5,-5,-2,1,-77,77,-20,19,-1,0,0,0],[28,-123,-566,701,46,108,11,-22,454,-711,-62,81,-5,0,0,0],[60,-839,-94,893,24,-61,60,109,-159,209,696,-946,-3,0,0,0],[41,-97,-206,173,76,-103,5,-11,110,-50,-39,45,1,0,0,0],[-25,12,-262,236,4,33,2,-6,297,-362,-35,40,-2,0,0,0],[4,-392,31,285,5,-25,65,-61,-103,115,405,-392,4,0,0,0],[-29,-473,84,373,3,-21,8,39,-107,118,555,-618,1,0,0,0],[-42,-451,-233,827,22,-10,25,6,216,-391,473,-661,156,0,0,0],[77,-152,-124,178,13,-27,7,-12,-50,72,-24,32,1,0,0,0],[76,-155,-160,197,14,-20,7,-13,-12,48,-28,37,1,0,0,0],[74,-230,-120,233,14,-30,9,-8,-61,80,66,-42,7,0,0,0],[2,38,34,-67,-2,-2,-2,-1,-29,31,-34,34,-2,-6356,4241,2567],[-12,25,-209,175,9,29,1,-7,229,-242,-58,60,0,25428,-28045,2964],[-22,-416,55,356,4,-21,16,23,-83,76,486,-497,23,28150,5423,-33453]])
lemma qMOk4:q121 qcM4.1 qcM4.2.1 72057594037927936 32768 72057594 qcM4.2.2.1 qcM4.2.2.2=true:=by decide +kernel
def qcM5:qTP:=(9,12,[116709070809289090,114010899007569882,126957597514910912,115491263508058779,111982482676512153,114173253022893878,126651802107706258,116825682167624822,126452788476845621,124634864051313139,37546562277049990,37515620408013566,37484323138812378,804744487903580,569033186202575,387144869374165],[[55,-14,-55,-26,5,-14,-3,3,-53,61,-15,11,-1,0,0,0],[72,-105,-24,21,-3,2,5,-10,-26,22,-37,43,-1,0,0,0],[-9,34,51,-120,-1,-3,-1,-1,-42,41,-25,24,-1,0,0,0],[33,-87,-434,516,22,88,8,-17,352,-535,-52,65,-3,0,0,0],[44,-521,-80,577,12,-28,27,86,-79,100,425,-601,-3,0,0,0],[22,-41,-157,116,48,-63,3,-8,113,-80,-34,37,1,0,0,0],[-11,12,-220,187,-1,28,2,-6,243,-287,-35,38,-1,0,0,0],[10,-220,-2,157,4,-12,43,-48,-52,56,210,-191,1,0,0,0],[-12,-291,34,234,3,-11,0,29,-56,61,327,-368,-1,0,0,0],[-17,-282,-210,580,9,4,10,7,195,-326,278,-410,110,0,0,0],[53,-98,-90,123,7,-13,5,-9,-25,35,-18,24,0,0,0,0],[53,-100,-116,135,7,-9,5,-10,2,20,-21,26,1,0,0,0],[53,-137,-90,146,7,-14,5,-5,-30,38,25,-6,3,0,0,0],[0,21,20,-36,-1,-1,-1,-1,-17,18,-18,18,-1,-5083,3082,2366],[-5,12,-156,132,2,20,1,-5,170,-173,-34,32,3,24638,-27195,2816],[-7,-220,20,188,2,-9,4,18,-41,37,247,-247,9,25988,3869,-29681]])
lemma qMOk5:q121 qcM5.1 qcM5.2.1 72057594037927936 32768 72057594 qcM5.2.2.1 qcM5.2.2.2=true:=by decide +kernel
def qMCerts:=[qcM0,qcM1,qcM2,qcM3,qcM4,qcM5]
lemma qMAllOk:qMCerts.all (fun c=>q121 c.1 c.2.1 72057594037927936 32768 72057594 c.2.2.1 c.2.2.2)=true:=by simp [qMCerts,qMOk0,qMOk1,qMOk2,qMOk3,qMOk4,qMOk5]
def qcE0:List TailIv:=[⟨0,109951162777,54975581388,54975581389,42234969332,[487555785026748,-143953309157649,445316325325952,210349265752319],[137603150157084,-2203905851196183,-550644575699002,191760094205850],[[-171,0,0,2],[236,-1027,-2651,-16540],[-105,-1,-1072,-4640],[11,0,113,1618]]⟩,⟨109951162777,219902325555,164926744166,54975581389,43950563720,[487609744593505,-144823171508792,445098794678087,210424895748481],[138675223469496,-2250116803448189,-563200989713300,195493709037240],[[-171,0,1,6],[238,-1033,-2681,-16758],[-104,-2,-1080,-4698],[11,1,115,1636]]⟩,⟨219902325555,329853488332,274877906943,54975581389,45782719608,[487664129379037,-145711477433441,444876252943727,210502018033535],[139780586859439,-2298359711984261,-576307473448839,199402626918062],[[-171,1,2,10],[241,-1039,-2712,-16984],[-104,-4,-1089,-4759],[11,1,118,1656]]⟩,⟨329853488332,439804651110,384829069721,54975581389,47742742980,[487718952768992,-146619048189630,444648477834789,210580703520911],[140921222768525,-2348777729074893,-590002599666379,203499517846941],[[-171,1,2,14],[243,-1045,-2745,-17219],[-103,-6,-1097,-4822],[11,1,121,1676]]⟩,⟨439804651110,549755813887,494780232498,54975581389,49843389496,[487774228957601,-147546763667903,444415231266973,210661028316588],[142099292097749,-2401528185040464,-604328748352564,207798323356798],[[-171,1,3,19],[245,-1051,-2778,-17465],[-103,-8,-1106,-4888],[10,2,123,1697]]⟩,⟨549755813887,659706976665,604731395276,54975581389,52099083976,[487829973021546,-148495568279541,444176257778830,210743074247421],[143317155951215,-2456784424847174,-619332598671465,212314422550896],[[-171,1,4,23],[248,-1058,-2813,-17720],[-102,-10,-1116,-4956],[10,2,126,1719]]⟩,⟨659706976665,714682558054,687194767359,27487790695,13472877480,[487872097724159,-149221619541563,443993104942335,210805790959606],[144258215627919,-2499985470559457,-631061037255954,215854260901766],[[-171,1,4,26],[250,-1063,-2841,-17919],[-102,-11,-1123,-5010],[10,3,129,1736]]⟩,⟨714682558054,769658139443,742170348748,27487790695,13787670672,[487900335589701,-149712785211271,443869067073934,210848186948003],[144899410841199,-2529672137201935,-639119479034858,218291202205138],[[-171,1,5,29],[251,-1066,-2859,-18055],[-101,-12,-1128,-5046],[10,3,130,1748]]⟩,⟨769658139443,824633720832,797145930137,27487790695,14114645436,[487928699804479,-150209820966879,443743435857055,210891065160514],[145552095331860,-2560099924002983,-647378210056532,220792660768419],[[-171,2,5,31],[252,-1070,-2878,-18195],[-101,-13,-1133,-5083],[10,3,132,1760]]⟩,⟨824633720832,879609302221,852121511526,27487790695,14454467212,[487957192650333,-150712874406007,443616171406615,210934438451691],[146216659796677,-2591298252011507,-655845145268385,223361256246659],[[-171,2,6,33],[254,-1074,-2898,-18338],[-101,-14,-1138,-5122],[10,4,134,1772]]⟩,⟨879609302221,934584883609,907097092915,27487790694,14807849000,[487985816487327,-151222099029487,443487232249565,210978320201870],[146893514729930,-2623298167566009,-664528635452228,225999754694948],[[-171,2,6,36],[255,-1077,-2918,-18483],[-100,-15,-1143,-5161],[10,4,135,1785]]⟩,⟨934584883609,989560464998,962072674303,27487790695,15175554620,[488014573757737,-151737654569963,443356575236780,211022724346776],[147583091762117,-2656132458384419,-673437498283469,228711079098695],[[-171,2,6,38],[257,-1081,-2938,-18633],[-100,-16,-1149,-5201],[10,4,137,1798]]⟩,⟨989560464998,1044536046387,1017048255692,27487790695,15558402016,[488043466990327,-152259707344208,443224155448602,211067665409285],[148285845112450,-2689835779897431,-682581052126298,231498320837388],[[-171,2,7,41],[258,-1085,-2959,-18786],[-99,-17,-1154,-5242],[10,4,139,1811]]⟩,⟨1044536046387,1099511627776,1072023837081,27487790695,15957274504,[488072498804906,-152788430631104,443089926093524,211113158533505],[149002253166611,-2724444792897618,-691969152850839,234364752179975],[[-171,2,7,43],[260,-1089,-2981,-18942],[-99,-19,-1160,-5284],[10,5,141,1825]]⟩]
lemma qEOk0:qcE0.all (fun iv=>q86 281474976710656 2048 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcE1:List TailIv:=[⟨1099511627776,1154487209164,1126999418470,27487790694,16373117808,[488101671917218,-153324005077803,442953838399329,211159219521427],[149732820193118,-2759998313731174,-701612233999562,237313839923965],[[-171,2,8,46],[261,-1093,-3002,-19103],[-99,-20,-1166,-5327],[10,5,143,1839]]⟩,⟨1154487209164,1209462790553,1181974999858,27487790695,16806952436,[488130989144174,-153866619136500,442815841496051,211205864872350],[150478078212801,-2796537478390172,-711521350665030,240349260302565],[[-171,2,8,49],[263,-1097,-3025,-19268],[-98,-21,-1172,-5371],[9,5,145,1853]]⟩,⟨1209462790553,1264438371942,1236950581247,27487790695,17259878132,[488160453409471,-154416469534800,442675882289949,211253111825354],[151238589038082,-2834105922055105,-721708227492284,243474915301614],[[-172,2,9,51],[264,-1101,-3048,-19436],[-98,-22,-1178,-5416],[9,6,147,1868]]⟩,⟨1264438371942,1319413953331,1291926162636,27487790695,17733083104,[488190067749625,-154973761782693,442533905327695,211300978405116],[152014946500500,-2872749975819618,-732185311267606,246694950544934],[[-172,3,9,54],[266,-1105,-3071,-19610],[-97,-23,-1184,-5462],[9,6,149,1883]]⟩,⟨1319413953331,1374389534719,1346901744025,27487790694,18227850752,[488219835320454,-155538710719898,442389852649772,211349483471378],[152807778887810,-2912518882583587,-742965828623209,250013774929859],[[-172,3,9,57],[267,-1110,-3096,-19788],[-97,-25,-1191,-5510],[9,6,151,1899]]⟩,⟨1374389534719,1429365116108,1401877325413,27487790695,18745570280,[488249759404073,-156111541107356,442243663632071,211398646772446],[153617751614279,-2953465034342144,-754063849451629,253436082217033],[[-172,3,10,60],[269,-1114,-3120,-19970],[-97,-26,-1197,-5559],[9,7,153,1915]]⟩,⟨1429365116108,1484340697497,1456852906802,27487790695,19287748720,[488279843416421,-156692488267432,442095274814476,211448489003113],[154445570151404,-2995644233423906,-765494356710401,256966874808352],[[-172,3,10,63],[271,-1119,-3146,-20158],[-96,-27,-1204,-5609],[9,7,155,1931]]⟩,⟨1484340697497,1539316278886,1511828488191,27487790695,19856020784,[488310090915395,-157281798777598,441944619715151,211499031867454],[155291983249541,-3039115980566319,-777273323386595,260611489977774],[[-172,3,11,66],[272,-1124,-3172,-20351],[-96,-28,-1211,-5661],[9,7,157,1948]]⟩,⟨1539316278886,1594291860275,1566804069580,27487790695,20452164204,[488340505609647,-157879731223384,441791628629004,211550298147019],[156157786485793,-3083943793154779,-789417797507795,264375628859825],[[-172,3,11,69],[274,-1128,-3199,-20549],[-95,-30,-1218,-5714],[9,8,160,1965]]⟩,⟨1594291860275,1649267441664,1621779650969,27487790695,21078114220,[488371091368100,-158486557016673,441636228408690,211602311774980],[157043826177922,-3130195557405836,-801945996206677,268265388542516],[[-172,3,12,72],[276,-1133,-3227,-20753],[-95,-31,-1225,-5768],[9,8,162,1983]]⟩,⟨1649267441664,1704243023053,1676755232358,27487790695,21735981976,[488401852230280,-159102561286457,441478342226263,211655097916877],[157951003710196,-3177943918849966,-814877409999609,272287297664102],[[-172,3,12,75],[278,-1138,-3255,-20963],[-94,-33,-1233,-5825],[9,9,165,2002]]⟩,⟨1704243023053,1759218604442,1731730813747,27487790695,22428073104,[488432792417525,-159728043850007,441317889313358,211708683058705],[158880280323716,-3227266716119450,-828232918612632,276448355972915],[[-172,4,13,78],[280,-1143,-3284,-21180],[-94,-34,-1241,-5883],[8,9,167,2021]]⟩,⟨1759218604442,1814194185830,1786706395136,27487790694,23156911628,[488463916345193,-160363320273456,441154784677498,211763095103150],[159832682431743,-3278247463816593,-842034919893090,280756078380255],[[-172,4,13,82],[282,-1149,-3315,-21403],[-93,-36,-1249,-5942],[8,9,170,2041]]⟩,⟨1814194185830,1869169767219,1841681976524,27487790695,23925263356,[488495228635949,-161008723032005,440988938791804,211818363474915],[160809307529832,-3330975891142166,-856307473585877,285218544119522],[[-172,4,14,85],[284,-1154,-3346,-21633],[-93,-37,-1257,-6004],[8,10,173,2061]]⟩]
lemma qEOk1:qcE1.all (fun iv=>q86 281474976710656 2048 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcE2:List TailIv:=[⟨1869169767219,1924145348608,1896657557913,27487790695,24736166640,[488526734134288,-161664602781460,440820257254999,211874519236217],[161811330781687,-3385548544040394,-871076462039758,289844451723732],[[-172,4,14,88],[286,-1160,-3378,-21871],[-92,-39,-1266,-6068],[8,10,175,2082]]⟩,⟨1924145348608,1979120929997,1951633139302,27487790695,25592966872,[488558437922403,-162331329754182,440648640418197,211931595213633],[162840012374286,-3442069459864342,-886369770241028,294643180648489],[[-172,4,15,92],[288,-1166,-3411,-22116],[-92,-40,-1275,-6133],[8,11,178,2104]]⟩,⟨1979120929997,2034096511385,2006608720691,27487790694,26499350112,[488590345337584,-163009295294852,440473982974397,211989626137732],[163896705751842,-3500650925106890,-902217487981982,299624860509088],[[-172,4,16,96],[290,-1171,-3445,-22370],[-91,-42,-1284,-6201],[8,11,181,2126]]⟩,⟨2034096511385,2089072092774,2061584302079,27487790695,27459393060,[488622461991314,-163698913553250,440296173506083,212048648797047],[164982866855915,-3561414328507462,-918652137441003,304800449063130],[[-172,4,16,99],[293,-1178,-3481,-22632],[-90,-44,-1293,-6271],[8,12,184,2149]]⟩,⟨2089072092774,2144047674163,2116559883468,27487790695,28477607844,[488654793790288,-164400623354214,440115093985558,212108702208253],[166100064521426,-3624491124028397,-935708930031991,310181820270903],[[-172,5,17,103],[295,-1184,-3517,-22903],[-90,-45,-1303,-6344],[7,12,188,2174]]⟩,⟨2144047674163,2199023255552,2171535464857,27487790695,29559006544,[488687346959580,-165114890267642,439930619221935,212169827804637],[167249992204146,-3690023920757790,-953426057062370,315781864002020],[[-172,5,17,107],[297,-1190,-3555,-23184],[-89,-47,-1313,-6419],[7,13,191,2199]]⟩,⟨2199023255552,2253998836940,2226511046246,27487790694,30709166388,[488720128068251,-165842208905508,439742616247586,212232069645341],[168434481247674,-3758167719966660,-971845019582246,321614599248652],[[-172,5,18,111],[300,-1197,-3594,-23476],[-89,-49,-1324,-6497],[7,13,195,2225]]⟩,⟨2253998836940,2308974418329,2281486627634,27487790695,31934307916,[488753144057722,-166583105476699,439550943635849,212295474648210],[169655515935644,-3829091323306132,-991011003806326,327695303052199],[[-172,5,19,115],[302,-1204,-3635,-23779],[-88,-51,-1334,-6578],[7,14,198,2251]]⟩,⟨2308974418329,2363949999718,2336462209023,27487790695,33241392768,[488786402273283,-167338140635972,439355450740339,212360092849564],[170915250622134,-3902978940788862,-1010973309728815,334040657779408],[[-172,5,19,120],[305,-1211,-3677,-24093],[-87,-53,-1346,-6662],[7,14,202,2279]]⟩,⟨2363949999718,2418925581107,2391437790412,27487790695,34638229016,[488819910499171,-168107912669086,439155976844649,212425977694776],[172216029289706,-3980032032826517,-1031785842047311,340668919902927],[[-173,5,20,124],[308,-1218,-3721,-24420],[-86,-55,-1357,-6749],[7,15,206,2309]]⟩,⟨2418925581107,2446413371801,2432669476454,13743895347,8936192360,[488845210689010,-168695295799887,439003656023302,212476256810786],[173220077330543,-4040031241567123,-1047988526708977,345837747962621],[[-173,5,20,127],[310,-1224,-3755,-24673],[-86,-57,-1366,-6817],[6,15,209,2331]]⟩,⟨2446413371801,2473901162496,2460157267148,13743895348,9129647324,[488862159994772,-169091829902278,438900773424012,212510202464799],[173903636889800,-4081138302460909,-1059087677105650,349382778551362],[[-173,6,21,130],[311,-1228,-3779,-24847],[-86,-58,-1373,-6863],[6,16,211,2347]]⟩,⟨2473901162496,2501388953190,2487645057843,13743895347,9330042128,[488879176626500,-169492423166377,438796794897136,212544498325394],[174598975352291,-4123168299875271,-1070434574746629,353010471413002],[[-173,6,21,132],[313,-1232,-3802,-25024],[-85,-59,-1379,-6911],[6,16,213,2363]]⟩,⟨2501388953190,2528876743885,2515132848537,13743895348,9537725364,[488896261752997,-169897167338831,438691695816466,212579152611793],[175306474982227,-4166154605072684,-1082038142704303,356723856584430],[[-173,6,21,134],[314,-1236,-3827,-25205],[-85,-60,-1385,-6959],[6,16,215,2379]]⟩]
lemma qEOk2:qcE2.all (fun iv=>q86 281474976710656 2048 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcE3:List TailIv:=[⟨2528876743885,2556364534579,2542620639232,13743895347,9753070960,[488913416581283,-170306157506764,438585450662642,212614173846573],[176026536305967,-4210132276296691,-1093907754039263,360526118324711],[[-173,6,22,137],[316,-1240,-3851,-25389],[-84,-61,-1392,-7008],[6,17,217,2395]]⟩,⟨2556364534579,2583852325274,2570108429926,13743895348,9976476336,[488930642358426,-170719492267728,438478032977824,212649570871210],[176759579267135,-4255138169231708,-1106053261217356,364420605254282],[[-173,6,22,139],[317,-1244,-3877,-25578],[-84,-62,-1399,-7059],[6,17,220,2412]]⟩,⟨2583852325274,2611340115968,2597596220621,13743895347,10208367260,[488947940373507,-171137273911112,438369415317308,212685352862667],[177506044473507,-4301211056427584,-1118485027911594,368410841319076],[[-173,6,23,142],[319,-1249,-3903,-25771],[-84,-63,-1406,-7110],[6,17,222,2430]]⟩,⟨2611340115968,2638827906663,2625084011315,13743895348,10449195952,[488965311959694,-171559608611437,438259569197978,212721529351078],[178266394543514,-4348391756503469,-1131213963405221,372500537655008],[[-173,6,23,144],[321,-1253,-3929,-25968],[-83,-65,-1413,-7163],[6,18,224,2447]]⟩,⟨2638827906663,2666315697357,2652571802010,13743895347,10699449100,[488982758496469,-171986606635032,438148465043198,212758110238653],[179041115562900,-4396723274147284,-1144251559866239,376693605446217],[[-173,6,23,147],[322,-1258,-3956,-26170],[-83,-66,-1420,-7217],[6,18,227,2465]]⟩,⟨2666315697357,2693803488051,2680059592704,13743895347,10959645304,[489000281411991,-172418382560712,438036072123973,212795105819882],[179830718661426,-4446250951931832,-1157609932764556,380994169871575],[[-173,6,24,150],[324,-1262,-3984,-26376],[-82,-67,-1427,-7272],[5,19,229,2484]]⟩,⟨2693803488051,2721291278745,2707547383398,13743895347,11230341820,[489017882185627,-172855055516131,437922358495939,212832526803170],[180635741722506,-4497022635200867,-1171301864765003,385406585254764],[[-173,6,24,152],[326,-1267,-4012,-26588],[-82,-68,-1435,-7328],[5,19,232,2503]]⟩,⟨2721291278745,2748779069440,2735035174092,13743895348,11512135488,[489035562350655,-173296749430759,437807290931928,212870384333998],[181456751238464,-4549088851322604,-1185340853440816,389935451537898],[[-173,6,25,155],[327,-1271,-4041,-26804],[-81,-70,-1443,-7386],[5,19,234,2522]]⟩,⟨2748779069440,2776266860134,2762522964787,13743895347,11805667772,[489053323497148,-173743593307228,437690834849639,212908690019778],[182294344326907,-4602503004844932,-1199741163215387,394585632220092],[[-173,6,25,158],[329,-1276,-4071,-27025],[-81,-71,-1450,-7445],[5,20,237,2542]]⟩,⟨2776266860134,2803754650829,2790010755481,13743895348,12111627288,[489071167275078,-174195721512476,437572954234050,212947455956530],[183149150924727,-4657321590218773,-1214517881974917,399362273914898],[[-173,7,25,161],[331,-1281,-4101,-27252],[-80,-72,-1459,-7506],[5,20,240,2563]]⟩,⟨2803754650829,2831242441523,2817498546176,13743895347,12430757740,[489089095397635,-174653274090781,437453611553992,212986694757561],[184021836179131,-4713604424021510,-1229686982865395,404270827704767],[[-173,7,26,164],[333,-1286,-4132,-27485],[-80,-74,-1467,-7568],[5,21,243,2584]]⟩,⟨2831242441523,2858730232218,2844986336870,13743895348,12763858208,[489107109644784,-175116397100263,437332767672491,213026419584312],[184913103056200,-4771414898768450,-1245265391828353,409317072485544],[[-173,7,26,167],[335,-1291,-4164,-27723],[-79,-75,-1475,-7631],[5,21,245,2605]]⟩,⟨2858730232218,2886218022912,2872474127565,13743895347,13111791808,[489125211867105,-175585242975595,437210381750124,213066644179614],[185823695191926,-4830820260788965,-1261271061533538,414507140529360],[[-173,7,27,170],[337,-1297,-4197,-27968],[-79,-77,-1484,-7697],[5,22,248,2627]]⟩,⟨2886218022912,2913705813606,2899961918259,13743895347,13475489872,[489143403989910,-176059970918858,437086411140897,213107382903531],[186754400011797,-4891891914832558,-1277723052416183,419847545512374],[[-173,7,27,173],[339,-1302,-4230,-28219],[-78,-78,-1493,-7764],[4,22,251,2650]]⟩]
lemma qEOk3:qcE3.all (fun iv=>q86 281474976710656 2048 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcE4:List TailIv:=[⟨2913705813606,2941193604300,2927449708953,13743895347,13855961592,[489161688017681,-176540747321832,436960811279758,213148650772094],[187706052150612,-4954705758564693,-1294641621658387,425345213298859],[[-173,7,28,176],[341,-1308,-4264,-28477],[-78,-80,-1502,-7833],[4,22,254,2673]]⟩,⟨2941193604300,2968681394995,2954937499647,13743895348,14254298832,[489180066038867,-177027746222364,436833535561038,213190463499181],[188679537206441,-5019342550411690,-1312048321033123,431007515801468],[[-173,7,28,179],[343,-1313,-4300,-28742],[-77,-81,-1512,-7903],[4,23,258,2697]]⟩,⟨2968681394995,2996169185689,2982425290342,13743895347,14671687604,[489198540231055,-177521149798553,436704535206846,213232837541864],[189675795868843,-5085888314791707,-1329966104683102,436842308290445],[[-173,7,29,183],[345,-1319,-4336,-29014],[-77,-83,-1521,-7976],[4,23,261,2722]]⟩,⟨2996169185689,3023656976384,3009913081036,13743895348,15109414644,[489217112866569,-178021148904403,436573759124424,213275790149590],[190695828465957,-5154434789267553,-1348419448038859,442857970571010],[[-173,7,29,186],[347,-1325,-4373,-29294],[-76,-84,-1531,-8051],[4,24,264,2747]]⟩,⟨3023656976384,3051144767078,3037400871731,13743895347,15568881520,[489235786318535,-178527943651610,436441153751239,213319339417595],[191740699982518,-5225079918880272,-1367434479272600,449063452514704],[[-173,7,30,190],[349,-1331,-4412,-29582],[-76,-86,-1541,-8127],[4,24,268,2773]]⟩,⟨3051144767078,3078632557773,3064888662425,13743895348,16051614468,[489254563067463,-179041744041882,436306662886639,213363504344987],[192811545606719,-5297928403580001,-1387039124858487,455468324491841],[[-173,8,30,193],[352,-1338,-4451,-29878],[-75,-88,-1552,-8206],[4,25,271,2800]]⟩,⟨3078632557773,3106120348467,3092376453120,13743895347,16559280752,[489273445708396,-179562770655888,436170227508446,213408304898039],[193909576874650,-5373092305703833,-1407263271084750,462082833347114],[[-173,8,31,197],[354,-1344,-4492,-30183],[-74,-90,-1563,-8288],[3,26,275,2827]]⟩,⟨3106120348467,3133608139161,3119864243814,13743895347,17093701156,[489292436958693,-180091255404485,436031785573001,213453762079220],[195036088488810,-5450691725335559,-1428138943597288,468917964643092],[[-173,8,31,201],[356,-1351,-4534,-30498],[-74,-91,-1574,-8372],[3,26,279,2856]]⟩,⟨3133608139161,3161095929855,3147352034508,13743895347,17656873528,[489311539666515,-180627442349857,435891271796615,213499898002675],[196192465901613,-5530855552775406,-1449700507424727,475985512024508],[[-173,8,32,205],[359,-1358,-4577,-30822],[-73,-93,-1585,-8458],[3,27,283,2885]]⟩,⟨3161095929855,3188583720550,3174839825202,13743895348,18250987096,[489330756820093,-181171588604118,435748617416432,213546735976844],[197380193766603,-5613722308645449,-1471984890278609,483298154677078],[[-174,8,32,208],[361,-1365,-4622,-31156],[-72,-95,-1597,-8547],[3,27,287,2916]]⟩,⟨3188583720550,3216071511244,3202327615897,13743895347,18878451508,[489350091557868,-181723965314847,435603749928189,213594300595096],[198600865378487,-5699441083988077,-1495031832408777,490869544023581],[[-174,8,33,213],[364,-1372,-4668,-31502],[-72,-97,-1610,-8639],[3,28,291,2947]]⟩,⟨3216071511244,3243559301939,3229815406591,13743895348,19541919448,[489369547179604,-182284858747769,435456592798160,213642617835324],[199856193241589,-5788172594669910,-1518884166812382,498714400981366],[[-174,8,33,217],[367,-1380,-4715,-31859],[-71,-99,-1622,-8735],[2,29,295,2979]]⟩,⟨3243559301939,3271047092633,3257303197286,13743895347,20244320316,[489389127158600,-182854571478872,435307065146005,213691715169639],[201148020931134,-5880090366918659,-1543588134262425,506848625337918],[[-174,8,34,221],[370,-1387,-4764,-32228],[-70,-101,-1635,-8833],[2,29,300,3013]]⟩,⟨3271047092633,3298534883328,3284790987980,13743895348,20988897692,[489408835155128,-183433423709193,435155081395046,213741621685371],[202478336437852,-5975382073587173,-1569193738355200,515289419057959],[[-174,9,35,226],[372,-1395,-4815,-32610],[-70,-103,-1649,-8935],[2,30,304,3048]]⟩]
lemma qEOk4:qcE4.all (fun iv=>q86 281474976710656 2048 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcE5:List TailIv:=[⟨3298534883328,3326022674022,3312278778675,13743895347,21779244400,[489428675031257,-184021754718709,435000550885564,213792368218923],[203849287222672,-6074251044406827,-1595755146749503,524055425674508],[[-174,9,35,230],[375,-1403,-4867,-33005],[-69,-106,-1663,-9040],[2,31,309,3084]]⟩,⟨3326022674022,3353510464717,3339766569369,13743895348,22619357040,[489448650867239,-184619924476970,434843377446468,213843987504083],[205263197245822,-6176917977485141,-1623331145828750,533166888287072],[[-174,9,36,235],[378,-1412,-4922,-33415],[-68,-108,-1677,-9149],[2,31,314,3121]]⟩,⟨3353510464717,3380998255411,3367254360064,13743895347,23513688712,[489468766979670,-185228315432337,434683458919514,213896514336827],[206722586286739,-6283622884605560,-1651985657424302,542645829180541],[[-174,9,37,240],[382,-1421,-4978,-33840],[-67,-110,-1692,-9263],[1,32,319,3160]]⟩,⟨3380998255411,3408486046106,3394742150758,13743895348,24467215644,[489489027941661,-185847334503797,434520686629719,213949985758831],[208230191927466,-6394627308842933,-1681788327816889,552516254631141],[[-174,9,37,245],[385,-1430,-5037,-34282],[-66,-113,-1708,-9380],[1,33,325,3200]]⟩,⟨3408486046106,3422229941453,3415357993779,6871947674,6305466028,[489504321628338,-186318833282067,434396665265278,213990732870686],[209394321327678,-6480873013258148,-1704939293524317,560191670406952],[[-174,9,38,249],[387,-1437,-5082,-34624],[-66,-115,-1720,-9471],[1,34,329,3231]]⟩,⟨3422229941453,3435973836800,3429101889126,6871947674,6437044388,[489514565259274,-186636717454591,434313031045869,214018213780699],[210187069558984,-6539866667819171,-1720772783438292,565444995639948],[[-174,9,38,251],[389,-1442,-5113,-34858],[-65,-116,-1728,-9534],[1,34,331,3252]]⟩,⟨3435973836800,3449717732147,3442845784473,6871947674,6573163596,[489524847934309,-186957512392896,434228615641015,214045953955135],[210993640009079,-6600104950310223,-1736938504841318,570811781607112],[[-174,9,39,254],[391,-1447,-5145,-35096],[-65,-117,-1737,-9597],[1,34,334,3274]]⟩,⟨3449717732147,3463461627495,3456589679821,6871947674,6714044072,[489535170339120,-187281279907083,434143402552381,214073959029372],[211814476832271,-6661630680145881,-1753447855190938,576295962694689],[[-174,9,39,257],[393,-1452,-5177,-35340],[-64,-119,-1745,-9662],[0,35,337,3296]]⟩,⟨3463461627495,3477205522842,3470333575168,6871947674,6859919660,[489545533181568,-187608083947980,434057374711846,214102234835503],[212650044933560,-6724488745833590,-1770312781809749,581901664130666],[[-174,9,39,259],[395,-1457,-5210,-35588],[-64,-120,-1754,-9728],[0,35,340,3319]]⟩,⟨3477205522842,3490949418189,3484077470515,6871947674,7011040088,[489555937192750,-187937990711441,433970514453782,214130787411956],[213500831244821,-6788726234776068,-1787545816346388,587633213983621],[[-174,10,40,262],[396,-1462,-5244,-35842],[-63,-122,-1763,-9796],[0,36,343,3342]]⟩,⟨3490949418189,3504693313536,3497821365862,6871947674,7167669688,[489566383128104,-188271068748997,433882803485659,214159623013700],[214367346098072,-6854392573095624,-1805160111895288,593495156089500],[[-174,10,40,265],[398,-1467,-5278,-36101],[-63,-123,-1772,-9865],[0,36,346,3366]]⟩,⟨3504693313536,3518437208884,3511565261210,6871947674,7330091220,[489576871768588,-188607389085728,433794222856716,214188748123126],[215250124705756,-6921539676487085,-1823169483042371,599492263999356],[[-174,10,41,268],[400,-1472,-5313,-36365],[-62,-124,-1781,-9935],[0,37,350,3390]]⟩]
lemma qEOk5:qcE5.all (fun iv=>q86 281474976710656 2048 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qEvIvs:=qcE0++qcE1++qcE2++qcE3++qcE4++qcE5
lemma qEvAllOk:qEvIvs.all (fun iv=>q86 281474976710656 2048 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=(qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ qEOk0 qEOk1) qEOk2) qEOk3) qEOk4) qEOk5)
lemma qEvChOk:q90 281474976710656 80 qEvIvs=true:=by decide +kernel
def qcO0:List TailIv:=[⟨0,109951162777,54975581388,54975581389,37469232620,[485540354695374,-141177260154403,444072873656458,210478721578516,500697826193612],[-11572695445169,-1938428424229618,-625159095838357,197786273728207,459204607630085],[[-199,0,-209,-3044,990],[273,-2053,-5001,-29005,-1356],[-123,-2,-2273,-11208,612],[13,0,239,3474,-64],[-457,1,655,9519,-3090]]⟩,⟨109951162777,219902325555,164926744166,54975581389,38875612284,[485534981713196,-141940902416470,443825885827254,210556705829959,500878995603138],[-15977282794717,-1971607333961878,-639513482625812,201518919974677,468441867196027],[[-198,-1,-215,-3115,1002],[273,-2064,-5046,-29293,-1385],[-122,-6,-2293,-11363,616],[13,1,244,3515,-64],[-456,4,668,9610,-3080]]⟩,⟨219902325555,329853488332,274877906943,54975581389,40369811324,[485527839832434,-142717728733467,443573177358643,210636179038248,501063843927415],[-20632371999610,-2005941078928082,-654454635190858,205411363691092,478044174321138],[[-196,-1,-222,-3189,1015],[273,-2074,-5093,-29591,-1415],[-120,-10,-2313,-11523,621],[12,2,250,3558,-64],[-455,6,682,9704,-3069]]⟩,⟨329853488332,439804651110,384829069721,54975581389,41959564500,[485518827680411,-143508202580663,443314511981530,210717205589038,501252518002823],[-25556258106772,-2041493778337160,-670019216222999,209473804455762,488033526035042],[[-194,-1,-229,-3266,1028],[273,-2085,-5141,-29897,-1445],[-118,-14,-2334,-11690,625],[12,3,256,3602,-64],[-454,8,695,9802,-3058]]⟩,⟨439804651110,549755813887,494780232498,54975581389,43653486828,[485507836408863,-144312813443923,443049638503041,210799854022098,501445173609824],[-30768952390251,-2078334568165236,-686247026896579,213717327191935,498433749938280],[[-192,-2,-236,-3347,1041],[272,-2096,-5191,-30214,-1477],[-116,-18,-2356,-11862,629],[12,4,262,3648,-64],[-453,11,710,9903,-3046]]⟩,⟨549755813887,659706976665,604731395276,54975581389,45461209508,[485494748985173,-145132078878005,442778289514420,210884197396000,501641976225797],[-36292383177588,-2116538116056485,-703181352619485,218154000716318,509270701590792],[[-190,-3,-244,-3431,1054],[272,-2108,-5242,-30540,-1509],[-114,-22,-2379,-12041,633],[12,5,268,3696,-64],[-452,14,725,10008,-3034]]⟩,⟨659706976665,769658139443,714682558054,54975581389,47393504464,[485479439399727,-145966546778498,442500179954950,210970313693863,501843101859986],[-42150625213917,-2156185202425888,-720869355852941,222796989814550,520572488333597],[[-188,-3,-252,-3520,1068],[272,-2120,-5295,-30878,-1543],[-112,-27,-2402,-12227,637],[11,6,274,3746,-64],[-451,17,741,10117,-3022]]⟩,⟨769658139443,879609302221,824633720832,54975581389,49462474252,[485461771777330,-146816797895422,442215005511967,211058286275879,502048737981747],[-48370162385175,-2197363378104091,-739362523706767,227660683072393,532369723814688],[[-186,-4,-261,-3612,1081],[271,-2132,-5350,-31228,-1578],[-110,-31,-2427,-12421,641],[11,7,281,3798,-64],[-450,20,757,10230,-3009]]⟩,⟨879609302221,989560464998,934584883609,54975581389,51681747404,[485441599378558,-147683448620579,441922440833888,211148204385277,502259084555011],[-54980189571122,-2240167710762416,-758717179490912,232760839121087,544695818299527],[[-184,-5,-270,-3709,1095],[271,-2144,-5407,-31590,-1614],[-108,-36,-2453,-12623,645],[11,8,288,3852,-64],[-449,23,774,10348,-2996]]⟩,⟨989560464998,1044536046387,1017048255692,27487790695,13360436964,[485424731320280,-148344591458676,441697958832268,211216977025231,502420063672297],[-60213245710936,-2273400006819861,-773835444543526,236751476699663,554309305343364],[[-182,-5,-278,-3785,1106],[271,-2154,-5450,-31870,-1642],[-107,-40,-2473,-12779,647],[10,9,294,3895,-63],[-448,25,787,10440,-2986]]⟩,⟨1044536046387,1099511627776,1072023837081,27487790695,13669541312,[485412618481821,-148790825993298,441545809342577,211263484367885,502528968675089],[-63841309974337,-2296118359314549,-784216602738114,239495071936822,560903137552939],[[-181,-6,-283,-3837,1113],[270,-2161,-5480,-32061,-1661],[-106,-42,-2486,-12887,649],[10,10,298,3924,-63],[-448,27,796,10502,-2979]]⟩]
lemma qOOk0:qcO0.all (fun iv=>q105 281474976710656 4096 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcO1:List TailIv:=[⟨1099511627776,1154487209164,1126999418470,27487790694,13990371760,[485399785696347,-149241543151467,441391607806154,211310534307522,502639176482710],[-67586306419037,-2319304579487112,-794849920322462,242308095719962,567650920824950],[[-180,-6,-288,-3891,1120],[270,-2167,-5510,-32256,-1680],[-105,-45,-2500,-12996,651],[10,11,301,3953,-63],[-447,28,805,10566,-2972]]⟩,⟨1154487209164,1209462790553,1181974999858,27487790695,14323546196,[485386209646484,-149696835805050,441235304069462,211358140658130,502750717695981],[-71453184114786,-2342974054995469,-805744726715213,245193167804381,574558149048609],[[-179,-7,-293,-3946,1128],[270,-2174,-5541,-32454,-1700],[-104,-48,-2515,-13108,653],[10,11,305,3984,-63],[-447,30,814,10632,-2965]]⟩,⟨1209462790553,1264438371942,1236950581247,27487790695,14669724100,[485371866022178,-150156799900054,441076846111363,211406317758296,502863624014817],[-75447161964403,-2367142883990909,-816910821506073,248153041700719,581630585707262],[[-178,-7,-299,-4002,1135],[269,-2181,-5573,-32656,-1720],[-102,-50,-2529,-13223,654],[10,12,309,4015,-63],[-446,32,824,10699,-2958]]⟩,⟨1264438371942,1319413953331,1291926162636,27487790695,15029609904,[485356729466229,-150621534599468,440916179948386,211455080498164,502977928292506],[-79573746996438,-2391827917874711,-828358504725923,251190613369813,588874280898618],[[-177,-8,-305,-4060,1142],[269,-2188,-5605,-32862,-1740],[-101,-53,-2544,-13340,656],[10,13,314,4046,-63],[-446,33,833,10767,-2950]]⟩,⟨1319413953331,1374389534719,1346901744025,27487790694,15403956856,[485340773516114,-151091142434853,440753249533824,211504444348165,503093664593474],[-83838754155502,-2417046807257154,-840098609507493,254308930609390,596295589679613],[[-176,-8,-311,-4119,1150],[269,-2195,-5637,-33072,-1761],[-100,-56,-2560,-13460,657],[10,13,318,4079,-62],[-445,35,843,10837,-2943]]⟩,⟨1374389534719,1429365116108,1401877325413,27487790695,15793571556,[485323970541776,-151565729467188,440587996650217,211554425389650,503210868254741],[-88248327733622,-2442818051399621,-852142537357786,257511203197061,603901191856813],[[-174,-9,-317,-4180,1157],[269,-2202,-5671,-33286,-1782],[-99,-59,-2575,-13583,659],[9,14,322,4112,-62],[-444,37,853,10908,-2935]]⟩,⟨1429365116108,1484340697497,1456852906802,27487790695,16199317304,[485306291679063,-152045405457788,440420360794655,211605040347586,503329575951426],[-92808964604149,-2469161051463249,-864502296293716,260800813862818,611698113360178],[[-173,-10,-323,-4243,1165],[268,-2210,-5705,-33504,-1804],[-98,-62,-2592,-13708,660],[9,15,327,4146,-62],[-444,39,864,10981,-2927]]⟩,⟨1484340697497,1539316278886,1511828488191,27487790695,16622122724,[485287706758437,-152530284049948,440250279056363,211656306625473,503449825766559],[-97527539435776,-2496096167908695,-877190542114021,264181330170724,619693749349200],[[-172,-10,-329,-4307,1172],[268,-2217,-5739,-33727,-1826],[-97,-65,-2608,-13837,661],[9,15,331,4181,-62],[-443,41,874,11056,-2919]]⟩,⟨1539316278886,1594291860275,1566804069580,27487790695,17062980056,[485268184228545,-153020482962303,440077685985853,211708242342696,503571657265616],[-102411332087667,-2523644782446797,-890220623119608,267656517400694,627895889222315],[[-171,-11,-336,-4374,1180],[268,-2225,-5774,-33955,-1848],[-96,-68,-2625,-13968,662],[9,16,336,4217,-61],[-443,43,885,11132,-2911]]⟩,⟨1594291860275,1649267441664,1621779650969,27487790695,17522959584,[485247691074216,-153516124194743,439902513455009,211760866374480,503695111576126],[-107468057407174,-2551829364966572,-903606628621977,271230352529569,636312743714689],[[-170,-12,-343,-4442,1187],[267,-2232,-5810,-34187,-1871],[-95,-71,-2642,-14103,664],[9,17,341,4254,-61],[-442,45,896,11210,-2903]]⟩,⟨1649267441664,1704243023053,1676755232358,27487790695,18003209920,[485226192728373,-154017334247917,439724690507278,211814198394704,503820231472798],[-112705897679667,-2580673545925393,-917363441623806,274907039423552,644952974293920],[[-168,-12,-350,-4512,1195],[267,-2240,-5847,-34424,-1895],[-94,-74,-2660,-14241,665],[9,18,346,4292,-61],[-441,47,908,11291,-2894]]⟩]
lemma qOOk1:qcO1.all (fun iv=>q105 281474976710656 4096 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcO2:List TailIv:=[⟨1704243023053,1759218604442,1731730813747,27487790695,18504969116,[485203652977334,-154524244357462,439544143197143,211868258921804,503947061468624],[-118133538009363,-2610202194737758,-931506796099323,278691025366921,653825725086630],[[-167,-13,-358,-4584,1203],[266,-2248,-5885,-34667,-1919],[-92,-78,-2678,-14383,666],[8,19,351,4330,-60],[-441,49,919,11373,-2886]]⟩,⟨1759218604442,1814194185830,1786706395136,27487790694,19029572456,[485180033858892,-155036990744175,439360794417909,211923069368051,504075647912496],[-123760204944204,-2640441504761636,-946053339353572,282587019067012,662940657596707],[[-166,-14,-365,-4658,1211],[266,-2256,-5923,-34915,-1943],[-91,-81,-2697,-14528,666],[8,19,356,4370,-60],[-440,51,931,11457,-2877]]⟩,⟨1814194185830,1869169767219,1841681976524,27487790695,19578461840,[485155295552497,-155555714881468,439174563716784,211978652092497,504206039093890],[-129595708696514,-2671419085551111,-961020699997638,286600010292503,672307988507241],[[-164,-15,-373,-4735,1219],[266,-2265,-5962,-35168,-1968],[-90,-85,-2716,-14677,667],[8,20,361,4411,-59],[-439,53,944,11543,-2868]]⟩,⟨1869169767219,1924145348608,1896657557913,27487790695,20153192896,[485129396260818,-156080563781665,438985367096060,212035030457939,504338285355278],[-135650489356245,-2703164063127951,-976427562145218,290735291322050,681938530895198],[[-163,-16,-382,-4814,1226],[265,-2273,-6002,-35427,-1994],[-89,-88,-2736,-14831,668],[8,21,367,4453,-59],[-439,55,956,11632,-2859]]⟩,⟨1924145348608,1979120929997,1951633139302,27487790695,20755451488,[485102292081849,-156611690302634,438793116799186,212092228892254,504472439212922],[-141935667542065,-2735707189103737,-992293746506009,294998480401081,691843739225137],[[-162,-17,-390,-4895,1234],[265,-2282,-6043,-35692,-2020],[-88,-92,-2756,-14988,669],[8,22,372,4496,-58],[-438,57,969,11723,-2850]]⟩,⟨1979120929997,2034096511385,2006608720691,27487790694,21387062404,[485073936870650,-157149253476768,438597721080221,212150272954536,504608555486890],[-148463099997396,-2769080959607596,-1008640299147695,299395547432595,702035758540933],[[-160,-18,-399,-4979,1242],[264,-2291,-6085,-35964,-2046],[-86,-95,-2777,-15149,669],[7,23,378,4540,-58],[-437,60,982,11816,-2840]]⟩,⟨2034096511385,2089072092774,2061584302079,27487790695,22050005472,[485044282089698,-157693418864182,438399083955160,212209189406486,504746691441107],[-155245440701488,-2803319745072764,-1025489588787981,303932842154500,712527478321885],[[-159,-19,-408,-5066,1251],[264,-2300,-6127,-36242,-2074],[-85,-99,-2799,-15315,669],[7,24,384,4586,-57],[-437,62,996,11912,-2830]]⟩,⟨2089072092774,2144047674163,2116559883468,27487790695,22746434072,[485013276646713,-158244358932470,438197104933323,212269006289582,504886906934443],[-162296208145571,-2838459932086961,-1042865413600365,308617125091768,723332591535915],[[-158,-20,-418,-5155,1259],[263,-2309,-6171,-36526,-2101],[-84,-103,-2821,-15486,670],[7,25,390,4633,-57],[-436,65,1010,12010,-2820]]⟩,⟨2144047674163,2199023255552,2171535464857,27487790695,23478687648,[484980866718682,-158802253465363,437991678726903,212329753008574,505029264583860],[-169629859509583,-2874540078650267,-1060793118640699,313455601608229,734465659488095],[[-156,-21,-428,-5247,1267],[263,-2318,-6216,-36818,-2130],[-83,-107,-2844,-15662,670],[7,26,397,4681,-56],[-435,67,1024,12112,-2810]]⟩,⟨2199023255552,2253998836940,2226511046246,27487790694,24249314756,[484946995560660,-159367290003233,437782694936397,212391460421973,505173829940872],[-177261872582081,-2911601084385619,-1079299725164710,318455959430640,745942183151227],[[-155,-22,-438,-5343,1275],[262,-2328,-6262,-37117,-2159],[-81,-111,-2867,-15842,670],[7,27,403,4731,-55],[-435,70,1039,12216,-2800]]⟩,⟨2253998836940,2308974418329,2281486627634,27487790695,25061098732,[484911603297727,-159939664318388,437570037709538,212454160940242,505320671682624],[-185208836380575,-2949686377431194,-1098414073271697,323626410066569,757778681752662],[[-153,-23,-449,-5442,1283],[262,-2337,-6309,-37423,-2189],[-80,-116,-2891,-16029,669],[6,28,410,4783,-54],[-434,72,1054,12323,-2789]]⟩]
lemma qOOk2:qcO2.all (fun iv=>q105 281474976710656 4096 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcO3:List TailIv:=[⟨2308974418329,2363949999718,2336462209023,27487790695,25917080160,[484874626698315,-160519580928717,437353585370895,212517888632496,505469861819105],[-193488551571581,-2988842120000593,-1118166979522781,328975734600317,769992779506496],[[-152,-25,-460,-5544,1292],[261,-2347,-6357,-37738,-2220],[-79,-120,-2916,-16221,669],[6,29,417,4836,-54],[-433,75,1070,12433,-2778]]⟩,⟨2363949999718,2418925581107,2391437790412,27487790695,26820586860,[484835998926865,-161107253653378,437133210019126,212582679342609,505621475918156],[-202120141947206,-3029117434854574,-1138591411410319,334513334418667,782603301501593],[[-150,-26,-471,-5650,1300],[260,-2358,-6406,-38061,-2251],[-77,-125,-2942,-16418,669],[6,30,424,4890,-53],[-433,78,1086,12547,-2767]]⟩,⟨2418925581107,2473901162496,2446413371801,27487790695,27775267456,[484795649273511,-161702906215087,436908777088290,212648570815775,505775593350224],[-211124178408900,-3070564655274606,-1159722680844919,340249287503546,795630379911866],[[-149,-28,-483,-5759,1308],[260,-2368,-6457,-38393,-2283],[-76,-129,-2968,-16622,668],[6,32,432,4947,-52],[-432,81,1103,12664,-2756]]⟩,⟨2473901162496,2528876743885,2501388953190,27487790695,28785130064,[484753502858193,-162306772893690,436680144869336,212715602836654,505932297554955],[-220522817125124,-3113239601479184,-1181598659138804,346194411021234,809095571861064],[[-147,-29,-496,-5873,1317],[259,-2379,-6509,-38734,-2316],[-75,-134,-2996,-16833,667],[6,33,439,5005,-51],[-431,84,1120,12785,-2744]]⟩,⟨2528876743885,2583852325274,2556364534579,27487790695,29854582088,[484709480306255,-162919099236605,436447163987267,212783817380432,506091676332073],[-230339953792675,-3157201886876371,-1204260016352155,352360331052243,823021990481888],[[-146,-31,-509,-5991,1325],[258,-2390,-6563,-39084,-2350],[-73,-139,-3024,-17051,666],[5,34,447,5066,-50],[-430,87,1137,12909,-2732]]⟩,⟨2583852325274,2638827906663,2611340115968,27487790695,30988487764,[484663497392149,-163540142832290,436209676828914,212853258778273,506253822159294],[-240601396236934,-3202515258054800,-1227750488314673,358759560437849,837434450946677],[[-144,-32,-522,-6113,1334],[258,-2401,-6618,-39445,-2384],[-72,-144,-3053,-17275,664],[5,36,455,5128,-49],[-429,90,1155,13038,-2719]]⟩,⟨2638827906663,2693803488051,2666315697357,27487790694,32192214200,[484615464647442,-164170174153788,435967516915544,212923973898858,506418832540383],[-251335057949080,-3249247973019930,-1252117175163800,365405585875828,852359633528824],[[-142,-34,-536,-6240,1342],[257,-2412,-6674,-39816,-2420],[-70,-150,-3084,-17508,663],[5,37,464,5193,-47],[-429,94,1174,13171,-2707]]⟩,⟨2693803488051,2748779069440,2721291278745,27487790695,33471704796,[484565286928729,-164809477480272,435720508213734,212996012347946,506586810386908],[-262571175588396,-3297473222893858,-1277410875866995,372312965583333,867826266087197],[[-141,-36,-551,-6372,1351],[256,-2424,-6732,-40198,-2457],[-69,-155,-3115,-17749,661],[5,38,473,5260,-46],[-428,97,1193,13308,-2694]]⟩,⟨2748779069440,2803754650829,2776266860134,27487790695,34833550592,[484512862940437,-165458351905752,435468464376948,213069426688169,506757864437778],[-274342553991699,-3347269603146477,-1303686463943184,379497439066242,883865328763709],[[-139,-38,-567,-6510,1360],[255,-2436,-6792,-40592,-2494],[-67,-161,-3147,-17998,659],[5,40,482,5329,-45],[-427,100,1214,13450,-2680]]⟩,⟨2803754650829,2858730232218,2831242441523,27487790695,36285081012,[484458084706769,-166117112445100,435211187909270,213144272681577,506932109721156],[-286684842839950,-3398721641408836,-1331003310476697,386976050794886,900510284149937],[[-137,-40,-583,-6653,1368],[254,-2448,-6854,-40998,-2533],[-66,-167,-3181,-18256,657],[4,41,491,5401,-43],[-426,104,1234,13598,-2666]]⟩,⟨2858730232218,2913705813606,2886218022912,27487790694,37834454964,[484400836986120,-166786091249476,434948469241276,213220609557884,507109668064153],[-299636849873761,-3451920390144517,-1359425761596012,394767289905682,917797336752728],[[-136,-42,-600,-6802,1377],[253,-2461,-6917,-41417,-2573],[-64,-173,-3216,-18524,654],[4,43,501,5476,-42],[-425,108,1256,13750,-2652]]⟩]
lemma qOOk3:qcO3.all (fun iv=>q105 281474976710656 4096 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcO4:List TailIv:=[⟨2913705813606,2941193604300,2927449708953,13743895347,9764859440,[484356206825057,-167294741277068,434747725372360,213278878351589,507245088438375],[-309776298440570,-3493024539565407,-1381509954846329,400827902374025,931207484391101],[[-134,-44,-613,-6918,1383],[253,-2471,-6966,-41741,-2604],[-63,-177,-3243,-18732,652],[4,44,509,5534,-40],[-424,111,1272,13868,-2641]]⟩,⟨2941193604300,2968681394995,2954937499647,13743895348,9978963996,[484325616183796,-167637220223443,434612077256233,213318223560617,507336472546208],[-316749115513408,-3521025551795875,-1396615585607012,404976746912482,940369196375440],[[-133,-45,-622,-6998,1387],[252,-2477,-6999,-41961,-2624],[-62,-180,-3262,-18873,650],[4,45,514,5574,-40],[-424,113,1284,13949,-2634]]⟩,⟨2968681394995,2996169185689,2982425290342,13743895347,10200555000,[484294335983929,-167982457680356,434474938547409,213357978303950,507428760277620],[-323899488325096,-3549521180948887,-1412038979761437,409215650735117,949714639672215],[[-132,-46,-631,-7079,1392],[252,-2484,-7033,-42184,-2646],[-62,-184,-3281,-19018,648],[4,46,519,5614,-39],[-424,115,1295,14031,-2626]]⟩,⟨2996169185689,3023656976384,3009913081036,13743895348,10429991632,[484262348579724,-168330502646784,434336277712959,213398151520878,507521969855777],[-331233738182359,-3578525789138382,-1427790480111014,413547593843361,959249603322359],[[-132,-48,-641,-7162,1396],[251,-2491,-7067,-42412,-2667],[-61,-187,-3300,-19165,647],[4,47,525,5656,-38],[-423,117,1307,14114,-2619]]⟩,⟨3023656976384,3051144767078,3037400871731,13743895347,10667650904,[484229635693743,-168681405553035,434196062187516,213438752448231,507616120081457],[-338758483940177,-3608054331970871,-1443880891979671,417975690962316,968980129841588],[[-131,-49,-650,-7247,1400],[251,-2498,-7102,-42643,-2689],[-60,-190,-3320,-19316,645],[3,48,530,5698,-37],[-423,119,1319,14200,-2611]]⟩,⟨3051144767078,3078632557773,3064888662425,13743895348,10913937040,[484196178386936,-169035218320150,434054258326872,213479790633899,507711230358473],[-346480659648878,-3638122390704506,-1460321509757248,422503199333142,978912529559290],[[-130,-50,-660,-7334,1404],[250,-2505,-7138,-42879,-2711],[-59,-194,-3340,-19469,643],[3,49,536,5741,-36],[-422,121,1331,14287,-2603]]⟩,⟨3078632557773,3106120348467,3092376453120,13743895347,11169275784,[484161957026939,-169391994422770,433910831358801,213521275951162,507807320720588],[-354407533478734,-3668746206597505,-1477124145324232,427133527060834,989053395964023],[[-129,-52,-671,-7422,1409],[250,-2512,-7174,-43118,-2733],[-59,-197,-3360,-19625,641],[3,50,542,5785,-35],[-422,123,1344,14375,-2595]]⟩,⟨3106120348467,3133608139161,3119864243814,13743895347,11434122272,[484126951254479,-169751788955249,433765745331096,213563218613847,507904411859938],[-362546728022078,-3699942717588086,-1494301158496444,431870242058880,999409622127791],[[-128,-53,-681,-7513,1413],[249,-2519,-7211,-43362,-2756],[-58,-201,-3381,-19785,638],[3,50,548,5829,-34],[-421,125,1356,14466,-2587]]⟩,⟨3133608139161,3161095929855,3147352034508,13743895347,11708958760,[484091139947697,-170114658701684,433618963056446,213605629192403,508002525157160],[-370906242101238,-3731729597533101,-1511865489680927,436717081647182,1009988418311903],[[-127,-55,-692,-7606,1417],[249,-2527,-7248,-43610,-2779],[-57,-205,-3402,-19948,636],[3,51,554,5875,-33],[-421,127,1369,14558,-2579]]⟩,⟨3161095929855,3188583720550,3174839825202,13743895348,11994300588,[484054501184283,-170480662209747,433470446054070,213648518630940,508101682713267],[-379494474206471,-3764125298188744,-1529830694917210,441677962855269,1020797330845568],[[-126,-56,-703,-7701,1421],[248,-2534,-7286,-43863,-2803],[-56,-208,-3424,-20114,634],[3,52,560,5922,-32],[-420,130,1382,14652,-2570]]⟩,⟨3188583720550,3216071511244,3202327615897,13743895347,12290693904,[484017012201226,-170849859868856,433320154487768,213691898265314,508201907383446],[-388320247713814,-3797149094185051,-1548210983523345,446756993495723,1031844262394241],[[-125,-58,-714,-7799,1426],[247,-2542,-7325,-44120,-2827],[-55,-212,-3447,-20285,631],[3,53,566,5970,-30],[-420,132,1396,14748,-2562]]⟩]
lemma qOOk4:qcO4.all (fun iv=>q105 281474976710656 4096 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qcO5:List TailIv:=[⟨3216071511244,3243559301939,3229815406591,13743895348,12598724520,[483978649352021,-171222313992804,433168047100195,213735779842325,508303222812902],[-397392838039160,-3830821131236226,-1567021258569297,451958484074113,1043137493735018],[[-124,-59,-726,-7898,1430],[247,-2549,-7364,-44382,-2851],[-54,-216,-3469,-20458,628],[3,55,573,6019,-29],[-419,134,1410,14846,-2553]]⟩,⟨3243559301939,3271047092633,3257303197286,13743895347,12919013872,[483939388061099,-171598088907414,433014081142971,213780175540144,508405653474928],[-406722001910685,-3865162477888874,-1586277160443159,457286960614058,1054685707180397],[[-123,-61,-738,-8000,1434],[246,-2557,-7404,-44649,-2876],[-54,-220,-3493,-20636,625],[2,56,579,6069,-28],[-419,137,1424,14946,-2544]]⟩,⟨3271047092633,3298534883328,3284790987980,13743895348,13252228448,[483899202775315,-171977251043239,432858212302463,213825097990010,508509224711312],[-416318008946573,-3900195181086979,-1605995113773247,462747178476006,1066498011788287],[[-122,-62,-750,-8105,1438],[246,-2565,-7445,-44922,-2901],[-53,-224,-3516,-20817,622],[2,57,586,6120,-27],[-418,139,1438,15049,-2535]]⟩,⟨3298534883328,3326022674022,3312278778675,13743895347,13599080612,[483858066912205,-172359869034092,432700394620707,213870560299360,508613962775345],[-426191675764710,-3935942325934209,-1626192378037840,468344137267908,1078583970535182],[[-121,-64,-762,-8213,1442],[245,-2573,-7487,-45199,-2927],[-52,-228,-3541,-21003,619],[2,58,593,6172,-25],[-418,142,1453,15153,-2526]]⟩,⟨3326022674022,3353510464717,3339766569369,13743895348,13960330104,[483815952804804,-172746013821425,432540580411299,213916576076444,508719894877536],[-436354402853440,-3972428099991994,-1646887102184028,474083096943878,1090953629620777],[[-120,-66,-775,-8323,1446],[244,-2581,-7529,-45482,-2953],[-51,-232,-3566,-21193,616],[2,59,600,6226,-24],[-417,144,1468,15260,-2517]]⟩,⟨3353510464717,3380998255411,3367254360064,13743895347,14336792476,[483772831642692,-173135758765441,432378720169641,213963159456599,508827049234357],[-446818214481063,-4009677862572947,-1668098383660119,479969595210712,1103617550119228],[[-119,-68,-789,-8436,1450],[244,-2590,-7572,-45771,-2980],[-50,-237,-3591,-21387,613],[2,60,607,6281,-23],[-417,147,1483,15370,-2507]]⟩,⟨3380998255411,3408486046106,3394742150758,13743895348,14729342508,[483728673409005,-173529179763013,432214762477279,214010325130272,508935455120140],[-457595801928936,-4047718219451988,-1689846332261801,486009466361854,1116586842186660],[[-118,-70,-802,-8552,1454],[243,-2598,-7616,-46066,-3007],[-49,-241,-3617,-21586,609],[2,61,615,6337,-21],[-416,150,1499,15481,-2497]]⟩,⟨3408486046106,3435973836800,3422229941453,13743895347,15138917380,[483683446813033,-173926355373413,432048653899669,214058088372975,509045142922512],[-468700570390076,-4086577103552556,-1712152139287577,492208861685862,1129873202087999],[[-116,-72,-816,-8671,1458],[242,-2607,-7661,-46367,-3034],[-48,-246,-3644,-21790,605],[2,63,622,6395,-20],[-416,152,1515,15596,-2488]]⟩,⟨3435973836800,3463461627495,3449717732147,13743895348,15566522812,[483637119218053,-174327366951999,431880338876995,214106465077297,509156144201538],[-480146689889257,-4126283862136755,-1735038152503953,498574271598939,1143488952305304],[[-115,-74,-831,-8793,1462],[242,-2616,-7707,-46674,-3062],[-47,-250,-3672,-21998,601],[1,64,630,6454,-18],[-415,155,1531,15713,-2478]]⟩,⟨3463461627495,3490949418189,3477205522842,13743895347,16013243816,[483589656563968,-174732298793000,431709759607264,214155471787194,509268491752997],[-491949150648459,-4166869351180641,-1758527957531783,505112549683180,1157447085051557],[[-114,-76,-846,-8919,1466],[241,-2625,-7754,-46987,-3091],[-47,-255,-3700,-22212,597],[1,65,638,6514,-17],[-414,158,1548,15833,-2467]]⟩,⟨3490949418189,3518437208884,3504693313536,13743895348,16480244876,[483541023284318,-175141238281660,431536855921215,214205125734695,509382219676032],[-504123823344985,-4208366037599484,-1782646466282815,511830938818559,1171761309519420],[[-113,-78,-861,-9048,1470],[240,-2634,-7801,-47307,-3120],[-46,-260,-3728,-22431,593],[1,66,646,6576,-15],[-414,161,1565,15956,-2457]]⟩]
lemma qOOk5:qcO5.all (fun iv=>q105 281474976710656 4096 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=by decide +kernel
def qOdIvs:=qcO0++qcO1++qcO2++qcO3++qcO4++qcO5
lemma qOdAllOk:qOdIvs.all (fun iv=>q105 281474976710656 4096 iv.ea iv.eb iv.em iv.h iv.R iv.xm iv.v iv.C)=true:=(qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ (qLAp _ _ _ qOOk0 qOOk1) qOOk2) qOOk3) qOOk4) qOOk5)
lemma qOdChOk:q90 281474976710656 80 qOdIvs=true:=by decide +kernel
def qHasSmall (N:Nat):Bool:=
 qICerts.any (fun c=>decide (c.1=N))||
 qCCerts.any (fun c=>decide (c.1=N))||
 qRCerts.any (fun c=>decide (c.1*c.2.1=N))||
 qACerts.any (fun c=>decide (c.1*c.2.1+1=N))||
 qMCerts.any (fun c=>decide ((c.1-1)*(c.2.1-1)+(c.2.1-1)+(c.1-1)=N))
lemma qSmallCov:(List.range 153).all (fun k=>qHasSmall (k+7))=true:=by decide +kernel
lemma qSmallEx (n:ℕ) (hlo:6≤n) (hhi:n≤158):
  ∃ K:ShapeMatrix n,HasRegularMorley K∧NoReflection K:=by
 have hmem:n+1-7<153:=by omega
 have hs:qHasSmall (n+1)=true:=by
  have h:=List.all_eq_true.mp qSmallCov (n+1-7) (List.mem_range.mpr hmem)
  rwa [show n+1-7+7=n+1 by omega] at h
 dsimp only [qHasSmall] at hs
 simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at hs
 rcases hs with (((⟨c,hc,hN⟩|⟨c,hc,hN⟩)|⟨c,hc,hN⟩)|⟨c,hc,hN⟩)|⟨c,hc,hN⟩
 · have hok:=List.all_eq_true.mp qIAllOk c hc
   rw [show n=c.1-1 by omega]
   exact q162 c.1 281474976710656 1024 281474 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 hok
 · have hok:=List.all_eq_true.mp qCAllOk c hc
   rw [show n=c.1-1 by omega]
   exact q141 c.1 4294967296 8192 866 c.2.1 c.2.2 hok
 · have hok:=List.all_eq_true.mp qRAllOk c hc
   rw [show n=c.1*c.2.1-1 by omega]
   exact q85 c.1 c.2.1 4294967296 1024 433 c.2.2.1 c.2.2.2 hok
 · have hok:=List.all_eq_true.mp qAAllOk c hc
   rw [show n=c.1*c.2.1 by omega]
   exact q104 c.1 c.2.1 4294967296 32768 1732 c.2.2.1 c.2.2.2 hok
 · have hok:=List.all_eq_true.mp qMAllOk c hc
   rw [show n=(c.1-1)*(c.2.1-1)+(c.2.1-1)+(c.1-1)-1 by omega]
   exact q122 c.1 c.2.1 72057594037927936 32768 72057594 c.2.2.1 c.2.2.2 hok
lemma main_proof (n:ℕ) (hn:6≤n):∃ K:ShapeMatrix n,HasRegularMorley K∧NoReflection K:=by
 by_cases hle:n≤158
 · exact qSmallEx n hn hle
 · have hge:159≤n:=by omega
   rcases Nat.mod_two_eq_zero_or_one n with h0|h1
   · have hm:80≤n/2:=by omega
     rw [show n=2*(n/2) by omega]
     exact q108 281474976710656 4096 (by norm_num) qOdIvs qOdChOk qOdAllOk (n/2) hm
   · have hm:80≤(n+1)/2:=by omega
     rw [show n=2*((n+1)/2)-1 by omega]
     exact q93 281474976710656 2048 (by norm_num) qEvIvs qEvChOk qEvAllOk ((n+1)/2) hm
end MorleyProof
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01216.main := by
 intro n hn
 exact MorleyProof.main_proof n hn
