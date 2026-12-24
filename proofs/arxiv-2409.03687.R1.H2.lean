import OMAReductions.R_arxiv_2409_03687_R1
-- Credits: h16 (Cayley transfer, adapts mo-414937), wCW (Schur-Weyl kit), wDC (P2, P5; P5 adapts DeepMind PaperLib OscillatoryMonotone.lean, Apache-2.0).
section
namespace OMA.WeylU
open MeasureTheory Filter Set Matrix
open scoped Topology ComplexOrder
section HermAndUnitary
abbrev zQ1 (n:ℕ):=Fin n->Fin n->ℝ
def zQ0 {n:ℕ} (A:zQ1 n):Matrix (Fin n) (Fin n) ℂ:=
 fun i j=>
    if i=j then (A i i:ℂ)
    else if i<j then (A i j:ℂ)+(A j i:ℂ)*Complex.I
    else (A j i:ℂ)-(A i j:ℂ)*Complex.I
def zQ9 {n:ℕ} (H:Matrix (Fin n) (Fin n) ℂ):zQ1 n:=
 fun i j=>if i<=j then (H i j).re else (H j i).im
lemma zQ3 {n:ℕ} (A:zQ1 n):(zQ0 A).IsHermitian:=by
 ext i j
 simp only [conjTranspose_apply,zQ0,RCLike.star_def]
 rcases lt_trichotomy i j with hlt | rfl | hgt
 · have hne:i≠j:=ne_of_lt hlt
   have hne':j≠i:=ne_of_gt hlt
   have hnot:¬j< i:=not_lt_of_gt hlt
   simp [hne,hne',hlt,hnot]
 · simp
 · have hne:i≠j:=ne_of_gt hgt
   have hne':j≠i:=ne_of_lt hgt
   have hnot:¬i<j:=not_lt_of_gt hgt
   simp [hne,hne',hgt,hnot,sub_eq_add_neg]
lemma zQ1f {n:ℕ} (A:zQ1 n):zQ9 (zQ0 A)=A:=by
 ext i j
 simp only [zQ9,zQ0]
 rcases lt_trichotomy i j with hlt | rfl | hgt
 · have hle:i<=j:=le_of_lt hlt
   have hne:i≠j:=ne_of_lt hlt
   simp [hle,hne,hlt]
 · simp
 · have zQ8a:¬i<=j:=not_le_of_gt hgt
   have hne:j≠i:=ne_of_lt hgt
   simp [zQ8a,hne,hgt]
lemma zQ3d {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
 (hH:H.IsHermitian):zQ0 (zQ9 H)=H:=by
 ext i j
 simp only [zQ0,zQ9]
 rcases lt_trichotomy i j with hlt | rfl | hgt
 · have hne:i≠j:=ne_of_lt hlt
   have hle:i<=j:=le_of_lt hlt
   have zQ8a:¬j<=i:=not_le_of_gt hlt
   simp only [hne,↓reduceIte,hlt,hle,zQ8a]
   exact Complex.re_add_im (H i j)
 · simp only [↓reduceIte,le_refl]
   have zQ42:star (H i i)=H i i:=by
      have:=congr_fun (congr_fun hH i) i
      simpa [conjTranspose_apply] using this
   rw [RCLike.star_def] at zQ42
   exact Complex.ext (by simp) (by
      have him:=congr_arg Complex.im zQ42
      simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith)
 · have hne:i≠j:=ne_of_gt hgt
   have zQlf:¬i<j:=not_lt_of_gt hgt
   have hle:j<=i:=le_of_lt hgt
   have zQ8a:¬i<=j:=not_le_of_gt hgt
   simp only [hne,↓reduceIte,zQlf,hle,zQ8a]
   have hsym:star (H j i)=H i j:=by
      have:=congr_fun (congr_fun hH i) j
      simpa [conjTranspose_apply] using this
   rw [←hsym,RCLike.star_def]
   apply Complex.ext<;>simp
lemma zQ67 {n:ℕ} (A B:zQ1 n):
 zQ0 (A+B)=zQ0 A+zQ0 B:=by
 ext i j
 simp only [zQ0,Pi.add_apply,Matrix.add_apply]
 split_ifs<;>push_cast<;>ring
lemma zQ94 {n:ℕ} (r:ℝ) (A:zQ1 n):
 zQ0 (r•A)=r•zQ0 A:=by
 ext i j
 simp only [zQ0,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
 split_ifs<;>push_cast<;>ring
lemma zQdd {n:ℕ} (H K:Matrix (Fin n) (Fin n) ℂ):
 zQ9 (H+K)=zQ9 H+zQ9 K:=by
 ext i j
 simp only [zQ9,Pi.add_apply,Matrix.add_apply]
 split_ifs<;>simp
lemma zQ73 {n:ℕ} (H K:Matrix (Fin n) (Fin n) ℂ):
 zQ9 (H-K)=zQ9 H-zQ9 K:=by
 ext i j
 simp only [zQ9,Pi.sub_apply,Matrix.sub_apply]
 split_ifs<;>simp
lemma zQcf {n:ℕ} (r:ℝ) (H:Matrix (Fin n) (Fin n) ℂ):
 zQ9 (r•H)=r•zQ9 H:=by
 ext i j
 simp only [zQ9,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
 split_ifs<;>simp
lemma zQ1j (n:ℕ):Continuous (zQ0 (n:=n)):=by
 refine continuous_pi fun i=>continuous_pi fun j=>?_
 simp only [zQ0]
 split_ifs
 · exact Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_apply i))
 · exact (Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))).add
      ((Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_apply j))).mul
       continuous_const)
 · exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_apply j))).sub
      ((Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))).mul
       continuous_const)
lemma zQ3p (n:ℕ):Continuous (zQ9 (n:=n)):=by
 refine continuous_pi fun i=>continuous_pi fun j=>?_
 simp only [zQ9]
 split_ifs
 · exact Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i))
 · exact Complex.continuous_im.comp ((continuous_apply i).comp (continuous_apply j))
noncomputable def zQ46 (n:ℕ):
    (zQ1 n×zQ1 n)≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun p:=zQ0 p.1+Complex.I•zQ0 p.2
  map_add' p q:=by
    simp only [Prod.fst_add,Prod.snd_add,zQ67,smul_add]
    abel
  map_smul' r p:=by
    simp only [Prod.smul_fst,Prod.smul_snd,zQ94,RingHom.id_apply,smul_add]
    congr 1
    ext i j
    simp [Complex.real_smul]
    ring
  invFun M:=
    (zQ9 ((2⁻¹:ℂ)•(M+Mᴴ)),zQ9 ((-(Complex.I/2))•(M-Mᴴ)))
  left_inv p:=by
    have h1:(zQ0 p.1+Complex.I•zQ0 p.2)ᴴ=
        zQ0 p.1-Complex.I•zQ0 p.2:=by
      rw [conjTranspose_add,conjTranspose_smul,(zQ3 p.1).eq,
        (zQ3 p.2).eq,RCLike.star_def,Complex.conj_I,neg_smul,sub_eq_add_neg]
    ext i j
    · simp only [h1]
      have hs:(2⁻¹:ℂ)•((zQ0 p.1+Complex.I•zQ0 p.2)+
          (zQ0 p.1-Complex.I•zQ0 p.2))=zQ0 p.1:=by
        ext a b
        simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
        ring
      rw [hs,zQ1f]
    · simp only [h1]
      have hs :(-(Complex.I/2))•((zQ0 p.1+Complex.I•zQ0 p.2)-
          (zQ0 p.1-Complex.I•zQ0 p.2))=zQ0 p.2:=by
        ext a b
        simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
        calc-(Complex.I/2)*(zQ0 p.1 a b+Complex.I*zQ0 p.2 a b-
              (zQ0 p.1 a b-Complex.I*zQ0 p.2 a b))
            =-(Complex.I*Complex.I)*zQ0 p.2 a b:=by ring
          _=zQ0 p.2 a b:=by rw [Complex.I_mul_I];ring
      rw [hs,zQ1f]
  right_inv M:=by
    dsimp only
    have hH1:((2⁻¹:ℂ)•(M+Mᴴ)).IsHermitian:=by
      rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_add,conjTranspose_conjTranspose]
      have zQn2:star (2⁻¹:ℂ)=(2⁻¹:ℂ):=by
        rw [RCLike.star_def,map_inv₀,map_ofNat]
      rw [zQn2,add_comm]
    have hH2:((-(Complex.I/2))•(M-Mᴴ)).IsHermitian:=by
      rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose]
      have hc:star (-(Complex.I/2))=Complex.I/2:=by
        rw [RCLike.star_def,map_neg,map_div₀,Complex.conj_I,map_ofNat,neg_div,neg_neg]
      rw [hc]
      ext a b
      simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
      ring
    rw [zQ3d hH1,zQ3d hH2]
    ext a b
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    calc 2⁻¹*(M a b+Mᴴ a b)+Complex.I*(-(Complex.I/2)*(M a b-Mᴴ a b))
        =2⁻¹*(M a b+Mᴴ a b)-(Complex.I*Complex.I)/2*(M a b-Mᴴ a b):=by ring
      _=M a b:=by rw [Complex.I_mul_I];ring
def zQ1l {n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ):
    zQ1 n→ₗ[ℝ] zQ1 n where
 toFun H:=zQ9 (A*zQ0 H*Aᴴ)
 map_add' H K:=by
    rw [zQ67,Matrix.mul_add,Matrix.add_mul,zQdd]
 map_smul' r H:=by
    simp only [zQ94,Matrix.mul_smul,Matrix.smul_mul,zQcf,RingHom.id_apply]
lemma zQ3e {n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ)
 {H:Matrix (Fin n) (Fin n) ℂ} (hH:H.IsHermitian):
 (A*H*Aᴴ).IsHermitian:=by
 rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
  hH.eq,Matrix.mul_assoc]
lemma zQ74 {n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ):
    ∀ k : ℕ,
      LinearMap.det
        ({ toFun:=fun (f:Fin k->(Fin n->ℂ)) j=>A*ᵥ f j
           map_add':=fun f g=>by ext j i;simp [Matrix.mulVec_add]
           map_smul':=fun c f=>by ext j i;simp [Matrix.mulVec_smul]}:
          (Fin k->(Fin n->ℂ))→ₗ[ℂ] (Fin k->(Fin n->ℂ)))=A.det^k
  | 0 =>by
      simp [LinearMap.det_eq_one_of_subsingleton]
  | k + 1 =>by
      let T:(Fin (k+1)->(Fin n->ℂ))→ₗ[ℂ] (Fin (k+1)->(Fin n->ℂ)):=
        { toFun:=fun f j=>A*ᵥ f j
          map_add':=fun f g=>by ext j i;simp [Matrix.mulVec_add]
          map_smul':=fun c f=>by ext j i;simp [Matrix.mulVec_smul]}
      let Tk:(Fin k->(Fin n->ℂ))→ₗ[ℂ] (Fin k->(Fin n->ℂ)):=
        { toFun:=fun f j=>A*ᵥ f j
          map_add':=fun f g=>by ext j i;simp [Matrix.mulVec_add]
          map_smul':=fun c f=>by ext j i;simp [Matrix.mulVec_smul]}
      let e :(Fin (k+1)->(Fin n->ℂ))≃ₗ[ℂ] (Fin n->ℂ)×(Fin k->(Fin n->ℂ)):=
        { toFun:=fun f=>(f 0,Fin.tail f)
          map_add':=fun _ _=>rfl
          map_smul':=fun _ _=>rfl
          invFun:=fun p=>Fin.cons (α:=fun _=>Fin n->ℂ) p.1 p.2
          left_inv:=fun f=>Fin.cons_self_tail f
          right_inv:=fun p=>by
            apply Prod.ext
            · exact Fin.cons_zero (α:=fun _=>Fin n->ℂ) p.1 p.2
            · exact Fin.tail_cons (α:=fun _=>Fin n->ℂ) p.1 p.2}
      have zQ1r:e.toLinearMap∘ₗ T∘ₗ e.symm.toLinearMap=A.mulVecLin.prodMap Tk:=by
        apply LinearMap.ext
        intro p
        apply Prod.ext
        · change A*ᵥ (Fin.cons (α:=fun _=>Fin n->ℂ) p.1 p.2 0)=A*ᵥ p.1
          rw [Fin.cons_zero]
        · ext j i
          change (A*ᵥ (Fin.cons (α:=fun _=>Fin n->ℂ) p.1 p.2 j.succ)) i=(A*ᵥ p.2 j) i
          rw [Fin.cons_succ]
      change LinearMap.det T=A.det^(k+1)
      have zQku:LinearMap.det A.mulVecLin=A.det:=by
        change LinearMap.det (Matrix.toLin' A)=A.det
        exact LinearMap.det_toLin' A
      rw [←LinearMap.det_conj T e,zQ1r,LinearMap.det_prodMap,zQku,
        zQ74 A k,pow_succ']
lemma zQ4e {n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ):
    LinearMap.det
      ({ toFun:=fun M:Matrix (Fin n) (Fin n) ℂ=>A*M
         map_add':=fun M N=>Matrix.mul_add A M N
         map_smul':=fun _ _=>by simp}:
        Matrix (Fin n) (Fin n) ℂ→ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)=A.det^n:=by
  let e:Matrix (Fin n) (Fin n) ℂ≃ₗ[ℂ] (Fin n->(Fin n->ℂ)):=
    { toFun:=fun M j i=>M i j
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl
      invFun:=fun f i j=>f j i
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl}
  let L:Matrix (Fin n) (Fin n) ℂ→ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ:=
    { toFun:=fun M=>A*M
      map_add':=fun M N=>Matrix.mul_add A M N
      map_smul':=fun _ _=>by simp}
  change LinearMap.det L=A.det^n
  have zQ1r:e.toLinearMap∘ₗ L∘ₗ e.symm.toLinearMap=
      { toFun:=fun (f:Fin n->(Fin n->ℂ)) j=>A*ᵥ f j
        map_add':=fun f g=>by ext j i;simp [Matrix.mulVec_add]
        map_smul':=fun c f=>by ext j i;simp [Matrix.mulVec_smul]}:=by
    apply LinearMap.ext
    intro f
    ext j i
    change (A*Matrix.of (fun a b=>f b a)) i j=(A*ᵥ f j) i
    simp [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  rw [←LinearMap.det_conj L e,zQ1r]
  exact zQ74 A n
lemma zQ75 {n:ℕ} (B:Matrix (Fin n) (Fin n) ℂ):
    LinearMap.det
      ({ toFun:=fun M:Matrix (Fin n) (Fin n) ℂ=>M*B
         map_add':=fun M N=>Matrix.add_mul M N B
         map_smul':=fun _ _=>by simp}:
        Matrix (Fin n) (Fin n) ℂ→ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)=B.det^n:=by
  let tr:Matrix (Fin n) (Fin n) ℂ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ:=
    { toFun:=Matrix.transpose
      map_add':=Matrix.transpose_add
      map_smul':=fun c M=>Matrix.transpose_smul c M
      invFun:=Matrix.transpose
      left_inv:=Matrix.transpose_transpose
      right_inv:=Matrix.transpose_transpose}
  let R:Matrix (Fin n) (Fin n) ℂ→ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ:=
    { toFun:=fun M=>M*B
      map_add':=fun M N=>Matrix.add_mul M N B
      map_smul':=fun _ _=>by simp}
  change LinearMap.det R=B.det^n
  have zQ1r:tr.toLinearMap∘ₗ R∘ₗ tr.symm.toLinearMap=
      { toFun:=fun M:Matrix (Fin n) (Fin n) ℂ=>Bᵀ*M
        map_add':=fun M N=>Matrix.mul_add Bᵀ M N
        map_smul':=fun _ _=>by simp}:=by
    apply LinearMap.ext
    intro M
    change (Mᵀ*B)ᵀ=Bᵀ*M
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [←LinearMap.det_conj R tr,zQ1r,zQ4e,Matrix.det_transpose]
lemma zQ9g {n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ):
    |LinearMap.det (zQ1l A)| = ‖A.det‖ ^(2*n):=by
  let Ψ:Matrix (Fin n) (Fin n) ℂ→ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ:=
    { toFun:=fun M=>A*M*Aᴴ
      map_add':=fun M N=>by rw [Matrix.mul_add,Matrix.add_mul]
      map_smul':=fun _ _=>by simp}
  let L:Matrix (Fin n) (Fin n) ℂ→ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ:=
    { toFun:=fun M=>A*M
      map_add':=fun M N=>Matrix.mul_add A M N
      map_smul':=fun _ _=>by simp}
  let R:Matrix (Fin n) (Fin n) ℂ→ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ:=
    { toFun:=fun M=>M*Aᴴ
      map_add':=fun M N=>Matrix.add_mul M N Aᴴ
      map_smul':=fun _ _=>by simp}
  have hΨ_comp:Ψ=R.comp L:=by
    apply LinearMap.ext;intro M;rfl
  have hΨ_det:LinearMap.det Ψ=((‖A.det‖ ^(2*n):ℝ):ℂ):=by
    rw [hΨ_comp,LinearMap.det_comp,zQ75,zQ4e,
      Matrix.det_conjTranspose,<-mul_pow,RCLike.star_def,mul_comm,Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq,pow_mul]
  have hΨ_real:LinearMap.det (Ψ.restrictScalars ℝ)=(‖A.det‖ ^(2*n))^2:=by
    rw [LinearMap.det_restrictScalars,hΨ_det]
    change Algebra.norm ℝ (algebraMap ℝ ℂ (‖A.det‖ ^(2*n)))=_
    rw [Algebra.norm_algebraMap,Complex.finrank_real_complex]
  have zQ1r :(zQ46 n).symm.toLinearMap∘ₗ (Ψ.restrictScalars ℝ)∘ₗ
      (zQ46 n).symm.symm.toLinearMap=
      (zQ1l A).prodMap (zQ1l A):=by
    apply LinearMap.ext
    intro p
    have h1:A*(zQ0 p.1+Complex.I•zQ0 p.2)*Aᴴ=
        (A*zQ0 p.1*Aᴴ)+Complex.I•(A*zQ0 p.2*Aᴴ):=by
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    have h2:(A*(zQ0 p.1+Complex.I•zQ0 p.2)*Aᴴ)ᴴ=
        (A*zQ0 p.1*Aᴴ)-Complex.I•(A*zQ0 p.2*Aᴴ):=by
      rw [h1,conjTranspose_add,conjTranspose_smul,
        (zQ3e A (zQ3 p.1)).eq,
        (zQ3e A (zQ3 p.2)).eq,
        RCLike.star_def,Complex.conj_I,neg_smul,sub_eq_add_neg]
    apply Prod.ext
    · change zQ9 ((2⁻¹:ℂ)•(A*(zQ0 p.1+Complex.I•zQ0 p.2)*Aᴴ+
          (A*(zQ0 p.1+Complex.I•zQ0 p.2)*Aᴴ)ᴴ))=
          zQ9 (A*zQ0 p.1*Aᴴ)
      rw [h2,h1]
      congr 1
      ext a b
      simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
      ring
    · change zQ9 ((-(Complex.I/2))•(A*(zQ0 p.1+Complex.I•zQ0 p.2)*Aᴴ-
          (A*(zQ0 p.1+Complex.I•zQ0 p.2)*Aᴴ)ᴴ))=
          zQ9 (A*zQ0 p.2*Aᴴ)
      rw [h2,h1]
      congr 1
      ext a b
      simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
      calc-(Complex.I/2)*((A*zQ0 p.1*Aᴴ) a b+Complex.I*(A*zQ0 p.2*Aᴴ) a b-
            ((A*zQ0 p.1*Aᴴ) a b-Complex.I*(A*zQ0 p.2*Aᴴ) a b))
          =-(Complex.I*Complex.I)*(A*zQ0 p.2*Aᴴ) a b:=by ring
        _=(A*zQ0 p.2*Aᴴ) a b:=by rw [Complex.I_mul_I];ring
  have hsq:(LinearMap.det (zQ1l A))^2=(‖A.det‖ ^(2*n))^2:=by
    rw [←hΨ_real,<-LinearMap.det_conj (Ψ.restrictScalars ℝ) (zQ46 n).symm,zQ1r,
      LinearMap.det_prodMap,sq]
  have zQpw: |LinearMap.det (zQ1l A)| ^2=(‖A.det‖ ^(2*n))^2:=by
    rw [sq_abs];exact hsq
  have zQpx:0<= ‖A.det‖ ^(2*n):=by positivity
  nlinarith [abs_nonneg (LinearMap.det (zQ1l A))]
lemma zQ4 {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
    (hH:H.IsHermitian):(1-Complex.I•H).det≠0:=by
  intro hdet
  obtain ⟨v,zQn3,zQn4⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hHv:H*ᵥ v=(-Complex.I)•v:=by
    have h1:(1:Matrix (Fin n) (Fin n) ℂ)*ᵥ v-(Complex.I•H)*ᵥ v=0:=by
      simpa [Matrix.sub_mulVec] using zQn4
    have h2:Complex.I•(H*ᵥ v)=v:=by
      rw [Matrix.smul_mulVec,Matrix.one_mulVec] at h1
      exact (sub_eq_zero.mp h1).symm
    calc H*ᵥ v=(-Complex.I)•(Complex.I•(H*ᵥ v)):=by
          rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
      _=(-Complex.I)•v:=by rw [h2]
  have zQaa:star (dotProduct (star v) (H*ᵥ v))=dotProduct (star v) (H*ᵥ v):=by
    calc star (dotProduct (star v) (H*ᵥ v))
        =dotProduct (star (H*ᵥ v)) v:=(star_dotProduct (H*ᵥ v) v).symm
      _=dotProduct (star v ᵥ*Hᴴ) v:=by rw [Matrix.star_mulVec]
      _=dotProduct (star v) (H*ᵥ v):=by rw [hH.eq,Matrix.dotProduct_mulVec]
  have zQj7:dotProduct (star v) (H*ᵥ v)=
      (-Complex.I)*∑ i:Fin n,((‖v i‖ ^2:ℝ):ℂ):=by
    rw [hHv,dotProduct_smul,smul_eq_mul,dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun i _=>?_
    simp [RCLike.star_def,Complex.conj_mul']
  rw [zQj7] at zQaa
  have zQi7:star (∑ i:Fin n,((‖v i‖ ^2:ℝ):ℂ))=
      ∑ i:Fin n,((‖v i‖ ^2:ℝ):ℂ):=by
    rw [←Complex.ofReal_sum,RCLike.star_def,Complex.conj_ofReal]
  rw [star_mul',zQi7,RCLike.star_def,map_neg,Complex.conj_I,neg_neg] at zQaa
  have hsum_zero:∑ i:Fin n,(‖v i‖ ^2:ℝ)=0:=by
    have h1:Complex.I*(((∑ i:Fin n, ‖v i‖ ^2:ℝ):ℂ))=
        (-Complex.I)*(((∑ i:Fin n, ‖v i‖ ^2:ℝ):ℂ)):=by
      simpa [Complex.ofReal_sum] using zQaa
    have him:=congr_arg Complex.im h1
    simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im] at him
    linarith
  have hv0:v=0:=by
    ext i
    have hle: ‖v i‖ ^2<=∑ j:Fin n, ‖v j‖ ^2:=
      Finset.single_le_sum (fun j _=>sq_nonneg ‖v j‖) (Finset.mem_univ i)
    have hsq0: ‖v i‖ ^2=0:=le_antisymm (hle.trans_eq hsum_zero) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact zQn3 hv0
lemma zQ29 {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
 (hH:H.IsHermitian):(1+Complex.I•H).det≠0:=by
 have hneg:(-H).IsHermitian:=by
  rw [Matrix.IsHermitian,conjTranspose_neg,hH.eq]
 simpa [smul_neg,sub_neg_eq_add] using zQ4 hneg
lemma zQ2a {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
    (hH:H.IsHermitian):
    ‖(1-Complex.I•H).det‖ ^2=((1+H^2).det).re:=by
  have zQ1r:(1-Complex.I•H)ᴴ=1+Complex.I•H:=by
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,hH.eq,
      RCLike.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add]
  have zQ1w:(1-Complex.I•H)*(1+Complex.I•H)=1+H^2:=by
    have hII:(Complex.I•H)*(Complex.I•H)=-(H^2):=by
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul,pow_two]
    rw [Matrix.mul_add,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_smul,Matrix.one_mul,hII]
    abel
  have hdet:((1-Complex.I•H).det)*star ((1-Complex.I•H).det)=(1+H^2).det:=by
    rw [←Matrix.det_conjTranspose,zQ1r,<-Matrix.det_mul,zQ1w]
  have hre:=congr_arg Complex.re hdet
  rw [RCLike.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at hre
  exact hre
lemma zQ2v {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
    (hH:H.IsHermitian) (c:ℝ):
    ((c:ℂ)•(1:Matrix (Fin n) (Fin n) ℂ)+H^2).det=
      ∏ i:Fin n,((c+(hH.eigenvalues i)^2:ℝ):ℂ):=by
  let U:Matrix (Fin n) (Fin n) ℂ:=(hH.eigenvectorUnitary:Matrix (Fin n) (Fin n) ℂ)
  let D:Matrix (Fin n) (Fin n) ℂ:=diagonal (RCLike.ofReal∘hH.eigenvalues)
  have hU:U*Uᴴ=1:=Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU':Uᴴ*U=1:=Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have zQd9:H=U*D*Uᴴ:=by
    simpa [U,D,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hsq:H^2=U*(D*D)*Uᴴ:=by
    rw [pow_two,zQd9]
    calc (U*D*Uᴴ)*(U*D*Uᴴ)
        =U*D*(Uᴴ*U)*D*Uᴴ:=by simp only [Matrix.mul_assoc]
      _=U*(D*D)*Uᴴ:=by rw [hU',Matrix.mul_one];simp only [Matrix.mul_assoc]
  have zQn5:(c:ℂ)•(1:Matrix (Fin n) (Fin n) ℂ)+H^2=
      U*((c:ℂ)•1+D*D)*Uᴴ:=by
    rw [hsq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hU]
  rw [zQn5,Matrix.det_mul,Matrix.det_mul,mul_right_comm,<-Matrix.det_mul,hU,
    Matrix.det_one,one_mul]
  have zQ42:(c:ℂ)•(1:Matrix (Fin n) (Fin n) ℂ)+D*D=
      diagonal (fun i=>((c+(hH.eigenvalues i)^2:ℝ):ℂ)):=by
    ext i j
    simp only [D,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,diagonal_mul_diagonal,
      diagonal_apply,Function.comp_apply,RCLike.ofReal_eq_complex_ofReal,smul_eq_mul]
    split_ifs<;>push_cast<;>ring
  rw [zQ42,Matrix.det_diagonal]
lemma zQ21 {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
 (hH:H.IsHermitian):0<((1+H^2).det).re:=by
 have h:=zQ2v hH 1
 simp only [Complex.ofReal_one,one_smul] at h
 rw [h,<-Complex.ofReal_prod,Complex.ofReal_re]
 exact Finset.prod_pos fun i _=>by positivity
lemma zQ4t {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
 (hH:H.IsHermitian):1<=((1+H^2).det).re:=by
 have h:=zQ2v hH 1
 simp only [Complex.ofReal_one,one_smul] at h
 rw [h,<-Complex.ofReal_prod,Complex.ofReal_re]
 have h1:(1:ℝ)=∏ _:Fin n,(1:ℝ):=by simp
 rw [h1]
 exact Finset.prod_le_prod (fun _ _=>zero_le_one) fun i _=>by nlinarith [sq_nonneg (hH.eigenvalues i)]
noncomputable def zQ6 {n:ℕ} (H:Matrix (Fin n) (Fin n) ℂ):Matrix (Fin n) (Fin n) ℂ:=
 (1+Complex.I•H)*(1-Complex.I•H)⁻¹
noncomputable def zQa {n:ℕ} (U:Matrix (Fin n) (Fin n) ℂ):Matrix (Fin n) (Fin n) ℂ:=
 (-Complex.I)•((U-1)*(U+1)⁻¹)
lemma zQ39 {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
    (hH:H.IsHermitian):zQ6 H∈Matrix.unitaryGroup (Fin n) ℂ:=by
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,zQ6]
  have zQn6:IsUnit (1-Complex.I•H).det:=
    isUnit_iff_ne_zero.mpr (zQ4 hH)
  have zQn7:IsUnit (1+Complex.I•H).det:=
    isUnit_iff_ne_zero.mpr (zQ29 hH)
  have zQlg:(1-Complex.I•H)ᴴ=1+Complex.I•H:=by
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,hH.eq,
      RCLike.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add]
  have zQlh:(1+Complex.I•H)ᴴ=1-Complex.I•H:=by
    rw [conjTranspose_add,conjTranspose_one,conjTranspose_smul,hH.eq,
      RCLike.star_def,Complex.conj_I,neg_smul,<-sub_eq_add_neg]
  have zQ5m:(1-Complex.I•H)*(1+Complex.I•H)=
      (1+Complex.I•H)*(1-Complex.I•H):=by
    rw [Matrix.mul_add,Matrix.sub_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,
      Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul]
  have zQ8b:(1-Complex.I•H)⁻¹*(1+Complex.I•H)⁻¹=
      (1+Complex.I•H)⁻¹*(1-Complex.I•H)⁻¹:=by
    have h1:=Matrix.mul_inv_rev (1+Complex.I•H) (1-Complex.I•H)
    have h2:=Matrix.mul_inv_rev (1-Complex.I•H) (1+Complex.I•H)
    rw [←h1,<-h2,zQ5m]
  rw [conjTranspose_mul,Matrix.conjTranspose_nonsing_inv,zQlg,zQlh]
  calc (1+Complex.I•H)*(1-Complex.I•H)⁻¹*
        ((1+Complex.I•H)⁻¹*(1-Complex.I•H))
      = (1+Complex.I•H)*((1-Complex.I•H)⁻¹*(1+Complex.I•H)⁻¹)*
        (1-Complex.I•H):=by simp only [Matrix.mul_assoc]
    _ = (1+Complex.I•H)*((1+Complex.I•H)⁻¹*(1-Complex.I•H)⁻¹)*
        (1-Complex.I•H):=by rw [zQ8b]
    _ = ((1+Complex.I•H)*(1+Complex.I•H)⁻¹)*
        ((1-Complex.I•H)⁻¹*(1-Complex.I•H)):=by simp only [Matrix.mul_assoc]
    _ = 1:=by
        rw [Matrix.mul_nonsing_inv _ zQn7,Matrix.nonsing_inv_mul _ zQn6,Matrix.one_mul]
noncomputable def zQb {n:ℕ} (H:zQ1 n):Matrix.unitaryGroup (Fin n) ℂ:=
 ⟨zQ6 (zQ0 H),zQ39 (zQ3 H)⟩
lemma zQu {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
    (hH:H.IsHermitian):
    zQ6 H+1=(2:ℂ)•(1-Complex.I•H)⁻¹:=by
  have hdet:IsUnit (1-Complex.I•H).det:=
    isUnit_iff_ne_zero.mpr (zQ4 hH)
  unfold zQ6
  calc (1 + Complex.I•H)*(1-Complex.I•H)⁻¹+1
      = (1+Complex.I•H)*(1-Complex.I•H)⁻¹+
        (1-Complex.I•H)*(1-Complex.I•H)⁻¹:=by
          rw [Matrix.mul_nonsing_inv _ hdet]
    _=((1+Complex.I•H)+(1-Complex.I•H))*(1-Complex.I•H)⁻¹:=by
          rw [←Matrix.add_mul]
    _=(2:ℂ)•(1-Complex.I•H)⁻¹:=by
          have h2:(1+Complex.I•H)+(1-Complex.I•H)=(2:ℂ)•1:=by
            ext i j;simp [two_mul]
          rw [h2,Matrix.smul_mul,Matrix.one_mul]
lemma zQ8i {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
    (hH:H.IsHermitian):
    zQ6 H-1=(2*Complex.I)•(H*(1-Complex.I•H)⁻¹):=by
  have hdet:IsUnit (1-Complex.I•H).det:=
    isUnit_iff_ne_zero.mpr (zQ4 hH)
  unfold zQ6
  calc (1 + Complex.I•H)*(1-Complex.I•H)⁻¹-1
      = (1+Complex.I•H)*(1-Complex.I•H)⁻¹-
        (1-Complex.I•H)*(1-Complex.I•H)⁻¹:=by
          rw [Matrix.mul_nonsing_inv _ hdet]
    _=((1+Complex.I•H)-(1-Complex.I•H))*(1-Complex.I•H)⁻¹:=by
          rw [←Matrix.sub_mul]
    _=(2*Complex.I)•(H*(1-Complex.I•H)⁻¹):=by
          have h2:(1+Complex.I•H)-(1-Complex.I•H)=(2*Complex.I)•H:=by
            ext i j;simp;ring
          rw [h2,Matrix.smul_mul]
lemma zQ2w {n:ℕ} {H:Matrix (Fin n) (Fin n) ℂ}
    (hH:H.IsHermitian):zQa (zQ6 H)=H:=by
  have hdet:IsUnit (1-Complex.I•H).det:=
    isUnit_iff_ne_zero.mpr (zQ4 hH)
  have zQj8:(zQ6 H+1)⁻¹=(2⁻¹:ℂ)•(1-Complex.I•H):=by
    rw [zQu hH]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ two_ne_zero,one_smul,
      Matrix.nonsing_inv_mul _ hdet]
  unfold zQa
  rw [zQ8i hH,zQj8,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet,Matrix.mul_one,smul_smul,smul_smul]
  have hc:(-Complex.I)*(2*Complex.I)*2⁻¹=1:=by
    calc (-Complex.I)*(2*Complex.I)*2⁻¹
        =-(Complex.I*Complex.I)*(2*2⁻¹):=by ring
      _=1:=by rw [Complex.I_mul_I];norm_num
  rw [hc,one_smul]
lemma zQ4u {n:ℕ} {U:Matrix (Fin n) (Fin n) ℂ}
    (hU:U∈Matrix.unitaryGroup (Fin n) ℂ) (hdet:(U+1).det≠0):
    (zQa U).IsHermitian:=by
  have hUU:U*Uᴴ=1:=Matrix.mem_unitaryGroup_iff.mp hU
  have zQ5n:IsUnit (U+1).det:=isUnit_iff_ne_zero.mpr hdet
  have zQli:IsUnit (Uᴴ+1).det:=by
    rw [isUnit_iff_ne_zero,<-conjTranspose_one,<-conjTranspose_add,Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hdet
  have zQ5m:(U-1)*(U+1)=(U+1)*(U-1):=by
    simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,
      Matrix.one_mul,Matrix.mul_one]
    abel
  have zQ8b :(U-1)*(U+1)⁻¹=(U+1)⁻¹*(U-1):=by
    calc (U -1)*(U+1)⁻¹
        =(U+1)⁻¹*((U+1)*(U-1))*(U+1)⁻¹:=by
            rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ zQ5n,Matrix.one_mul]
      _=(U+1)⁻¹*((U-1)*(U+1))*(U+1)⁻¹:=by rw [zQ5m]
      _=(U+1)⁻¹*(U-1):=by
            rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ zQ5n,Matrix.mul_one]
  have hmul:(U+1)*((Uᴴ+1)⁻¹*(Uᴴ-1))=-(U-1):=by
    have h1:U+1=U*(Uᴴ+1):=by
      rw [Matrix.mul_add,hUU,Matrix.mul_one,add_comm]
    rw [h1,Matrix.mul_assoc,<-Matrix.mul_assoc (Uᴴ+1),Matrix.mul_nonsing_inv _ zQli,
      Matrix.one_mul,Matrix.mul_sub,hUU,Matrix.mul_one,neg_sub]
  have hkey :(Uᴴ+1)⁻¹*(Uᴴ-1)=-((U+1)⁻¹*(U-1)):=by
    calc (Uᴴ+1)⁻¹*(Uᴴ-1)
        =(U+1)⁻¹*((U+1)*((Uᴴ+1)⁻¹*(Uᴴ-1))):=by
            rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ zQ5n,Matrix.one_mul]
      _=(U+1)⁻¹*(-(U-1)):=by rw [hmul]
      _=-((U+1)⁻¹*(U-1)):=Matrix.mul_neg _ _
  rw [Matrix.IsHermitian,zQa,conjTranspose_smul,conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv,conjTranspose_add,conjTranspose_sub,conjTranspose_one,
    RCLike.star_def,map_neg,Complex.conj_I,neg_neg,hkey,<-zQ8b,smul_neg,neg_smul]
lemma zQ5r {n:ℕ} {U:Matrix (Fin n) (Fin n) ℂ}
    (hdet:(U+1).det≠0):zQ6 (zQa U)=U:=by
  have zQ5n:IsUnit (U+1).det:=isUnit_iff_ne_zero.mpr hdet
  have h1 : 1-Complex.I•zQa U=(2:ℂ)•(U+1)⁻¹:=by
    unfold zQa
    rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
    calc (1 :Matrix (Fin n) (Fin n) ℂ)-(U-1)*(U+1)⁻¹
        =(U+1)*(U+1)⁻¹-(U-1)*(U+1)⁻¹:=by rw [Matrix.mul_nonsing_inv _ zQ5n]
      _=((U+1)-(U-1))*(U+1)⁻¹:=by rw [←Matrix.sub_mul]
      _=(2:ℂ)•(U+1)⁻¹:=by
            have h2:(U+1)-(U-1)=(2:ℂ)•1:=by ext i j;simp [two_mul]
            rw [h2,Matrix.smul_mul,Matrix.one_mul]
  have h2 : 1+Complex.I•zQa U=(2:ℂ)•(U*(U+1)⁻¹):=by
    unfold zQa
    rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
    calc (1 :Matrix (Fin n) (Fin n) ℂ)+(U-1)*(U+1)⁻¹
        =(U+1)*(U+1)⁻¹+(U-1)*(U+1)⁻¹:=by rw [Matrix.mul_nonsing_inv _ zQ5n]
      _=((U+1)+(U-1))*(U+1)⁻¹:=by rw [←Matrix.add_mul]
      _=(2:ℂ)•(U*(U+1)⁻¹):=by
            have h2:(U+1)+(U-1)=(2:ℂ)•U:=by ext i j;simp [two_mul]
            rw [h2,Matrix.smul_mul]
  have zQn8:(1-Complex.I•zQa U)⁻¹=(2⁻¹:ℂ)•(U+1):=by
    rw [h1]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ two_ne_zero,one_smul,
      Matrix.nonsing_inv_mul _ zQ5n]
  unfold zQ6
  rw [h2,zQn8,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ zQ5n,Matrix.mul_one,smul_smul,mul_inv_cancel₀ two_ne_zero,one_smul]
lemma zQh {n:ℕ}:
 Continuous (fun M:Matrix (Fin n) (Fin n) ℂ=>M.det):=by
 simp_rw [Matrix.det_apply]
 refine continuous_finset_sum _ fun σ _=>Continuous.smul continuous_const ?_
 exact continuous_finset_prod _ fun i _=>
  (continuous_apply i).comp (continuous_apply (σ i))
lemma zQ14 {n:ℕ}:
 ContinuousOn (fun M:Matrix (Fin n) (Fin n) ℂ=>M⁻¹) {M | M.det≠0}:=by
 have zQi8:Continuous (fun M:Matrix (Fin n) (Fin n) ℂ=>M.adjugate):=by
  refine continuous_pi fun i=>continuous_pi fun j=>?_
  simp only [Matrix.adjugate_apply]
  refine zQh.comp ?_
  refine continuous_pi fun a=>continuous_pi fun b=>?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact continuous_const
  · exact (continuous_apply b).comp (continuous_apply a)
 have zQkv:∀ M:Matrix (Fin n) (Fin n) ℂ,M⁻¹=(M.det)⁻¹•M.adjugate:=fun M=>by
  rw [Matrix.inv_def,Ring.inverse_eq_inv']
 simp_rw [zQkv]
 change ContinuousOn (fun M:Matrix (Fin n) (Fin n) ℂ=>
  fun i j=>(M.det)⁻¹*M.adjugate i j) {M | M.det≠0}
 refine continuousOn_pi.mpr fun i=>continuousOn_pi.mpr fun j=>?_
 have h1:ContinuousOn (fun M:Matrix (Fin n) (Fin n) ℂ=>(M.det)⁻¹) {M | M.det≠0}:=
  ContinuousOn.inv₀ zQh.continuousOn (fun M hM=>hM)
 have h2:ContinuousOn (fun M:Matrix (Fin n) (Fin n) ℂ=>M.adjugate i j) {M | M.det≠0}:=
  ((continuous_apply j).comp ((continuous_apply i).comp zQi8)).continuousOn
 exact h1.mul h2
lemma zQv (n:ℕ):Continuous (zQb (n:=n)):=by
  refine Continuous.subtype_mk ?_ _
  have h1:Continuous (fun H:zQ1 n=>(1:Matrix (Fin n) (Fin n) ℂ)+
      Complex.I•zQ0 H):=
    continuous_const.add (Continuous.const_smul (zQ1j n) Complex.I)
  have h2:Continuous (fun H:zQ1 n=>(1:Matrix (Fin n) (Fin n) ℂ)-
      Complex.I•zQ0 H):=
    continuous_const.sub (Continuous.const_smul (zQ1j n) Complex.I)
  have zQlj:Continuous (fun H:zQ1 n=>
      ((1:Matrix (Fin n) (Fin n) ℂ)-Complex.I•zQ0 H)⁻¹):=
    zQ14.comp_continuous h2
      (fun H=>zQ4 (zQ3 H))
  exact h1.mul zQlj
end HermAndUnitary
section CayleyHaar
local instance instSecondCountableMatrix (n:ℕ):
 SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ):=
 inferInstanceAs (SecondCountableTopology (Fin n->Fin n->ℂ))
noncomputable local instance instMeasurableSpaceUnitary (n:ℕ):
 MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=borel _
local instance instBorelSpaceUnitary (n:ℕ):
 BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
noncomputable def zQc {n:ℕ} (H:zQ1 n):ℝ:=
 (((1+(zQ0 H)^2).det).re)⁻¹^n
lemma zQag {n:ℕ} (H:zQ1 n):0<zQc H:=by
 unfold zQc
 exact pow_pos (inv_pos.mpr (zQ21 (zQ3 H))) n
lemma zQ76 {n:ℕ} (H:zQ1 n):zQc H<=1:=by
 unfold zQc
 have h1:1<=((1+(zQ0 H)^2).det).re:=zQ4t (zQ3 H)
 have zQ8:(((1+(zQ0 H)^2).det).re)⁻¹<=1:=inv_le_one_of_one_le₀ h1
 have hnn:0<=(((1+(zQ0 H)^2).det).re)⁻¹:=by positivity
 exact pow_le_one₀ hnn zQ8
lemma zQ2x (n:ℕ):Continuous (zQc (n:=n)):=by
  unfold zQc
  have zQgu:Continuous (fun H:zQ1 n=>((1+(zQ0 H)^2).det).re):=
    Complex.continuous_re.comp
      (zQh.comp (continuous_const.add ((zQ1j n).pow 2)))
  exact (zQgu.inv₀ fun H=>ne_of_gt (zQ21 (zQ3 H))).pow n
noncomputable def zQ7 (n:ℕ):Measure (Matrix.unitaryGroup (Fin n) ℂ):=
 Measure.map (zQb (n:=n))
  (volume.withDensity (fun H=>ENNReal.ofReal (zQc H)))
lemma zQ24:
    ∀ {d:ℕ} (p:MvPolynomial (Fin d) ℂ),
      (∃ x:Fin d->ℝ,MvPolynomial.eval (fun i=>(x i:ℂ)) p≠0)->
      volume {x:Fin d->ℝ | MvPolynomial.eval (fun i=>(x i:ℂ)) p=0}=0
  | 0,p,⟨x₀,hx₀⟩=>by
      have hemp:{x:Fin 0->ℝ | MvPolynomial.eval (fun i=>(x i:ℂ)) p=0}=∅:=by
        ext x
        simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
        have hx:x=x₀:=Subsingleton.elim x x₀
        rw [hx]
        exact hx₀
      rw [hemp,measure_empty]
  | d + 1,p,⟨x₀,hx₀⟩=>by
      let q:Polynomial (MvPolynomial (Fin d) ℂ):=MvPolynomial.finSuccEquiv ℂ d p
      have zQfr:∀ (t:ℝ) (y:Fin d->ℝ),
          MvPolynomial.eval (fun i=>((Fin.cons (α:=fun _=>ℝ) t y) i:ℂ)) p=
            (q.map (MvPolynomial.eval (fun i=>(y i:ℂ)))).eval (t:ℂ):=by
        intro t y
        have h:=MvPolynomial.eval_eq_eval_mv_eval' (fun i:Fin d=>(y i:ℂ)) (t:ℂ) p
        have zQn9:(fun i:Fin (d+1)=>((Fin.cons (α:=fun _=>ℝ) t y) i:ℂ))=
            Fin.cons (α:=fun _=>ℂ) (t:ℂ) (fun i:Fin d=>(y i:ℂ)):=by
          ext i
          refine Fin.cases ?_ ?_ i<;>simp
        rw [zQn9,h]
      have zQja:q.map (MvPolynomial.eval (fun i=>((Fin.tail x₀) i:ℂ)))≠0:=by
        intro h0
        have hev:=zQfr (x₀ 0) (Fin.tail x₀)
        rw [Fin.cons_self_tail,h0,Polynomial.eval_zero] at hev
        exact hx₀ hev
      obtain ⟨m,hm⟩:∃ m:ℕ,
          MvPolynomial.eval (fun i=>((Fin.tail x₀) i:ℂ)) (q.coeff m)≠0:=by
        by_contra hall
        push Not at hall
        apply zQja
        ext m
        simp [Polynomial.coeff_map,hall m]
      have zQlk:volume {y:Fin d->ℝ | MvPolynomial.eval (fun i=>(y i:ℂ)) (q.coeff m)=0}=0:=
        zQ24 (q.coeff m) ⟨Fin.tail x₀,hm⟩
      let S:Set (Fin (d+1)->ℝ):={x | MvPolynomial.eval (fun i=>(x i:ℂ)) p=0}
      have zQkw:Continuous (fun x:Fin (d+1)->ℝ=>
          MvPolynomial.eval (fun i=>(x i:ℂ)) p):=by
        have h1:Continuous (fun x:Fin (d+1)->ℝ=>(fun i=>(x i:ℂ))):=
          continuous_pi fun i=>Complex.continuous_ofReal.comp (continuous_apply i)
        exact (MvPolynomial.continuous_eval p).comp h1
      have zQc0:MeasurableSet S:=(isClosed_eq zQkw continuous_const).measurableSet
      let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>ℝ) 0
      have hmp:MeasurePreserving e volume (volume.prod volume):=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _:Fin (d+1)=>ℝ) 0
      have hpre:S=e ⁻¹' (e '' S):=(e.preimage_image S).symm
      change volume S=0
      rw [hpre,hmp.measure_preimage (e.measurableSet_image.mpr zQc0).nullMeasurableSet,
        Measure.prod_apply_symm (e.measurableSet_image.mpr zQc0)]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_right
        (e.measurableSet_image.mpr zQc0)) |>.mpr ?_
      have hae:∀ᵐ y:Fin d->ℝ ∂volume,
          MvPolynomial.eval (fun i=>(y i:ℂ)) (q.coeff m)≠0:=by
        rw [ae_iff]
        simpa using zQlk
      filter_upwards [hae] with y hy
      have zQll:q.map (MvPolynomial.eval (fun i=>(y i:ℂ)))≠0:=by
        intro h0
        have:=congr_arg (fun r=>Polynomial.coeff r m) h0
        simp [Polynomial.coeff_map] at this
        exact hy this
      have zQgw:(Prod.mk · y) ⁻¹' (e '' S)⊆
          {t:ℝ | (q.map (MvPolynomial.eval (fun i=>(y i:ℂ)))).eval (t:ℂ)=0}:=by
        intro t ht
        simp only [mem_preimage,mem_image] at ht
        obtain ⟨x,hxS,hxe⟩:=ht
        have zQna:x=Fin.cons t y:=by
          have h1:=congr_arg e.symm hxe
          rw [e.symm_apply_apply] at h1
          rw [h1]
          ext j
          refine Fin.cases ?_ ?_ j<;>simp [e]
        change (q.map (MvPolynomial.eval (fun i=>(y i:ℂ)))).eval (t:ℂ)=0
        rw [←zQfr t y,<-zQna]
        exact hxS
      have hfin:Set.Finite
          {t:ℝ | (q.map (MvPolynomial.eval (fun i=>(y i:ℂ)))).eval (t:ℂ)=0}:=by
        have zQlm:((q.map (MvPolynomial.eval (fun i=>(y i:ℂ)))).roots.toFinset:Set ℂ).Finite:=
          Finset.finite_toSet _
        change (Complex.ofReal ⁻¹'
          {z:ℂ | (q.map (MvPolynomial.eval (fun i=>(y i:ℂ)))).eval z=0}).Finite
        refine Set.Finite.preimage (Complex.ofReal_injective.injOn) (zQlm.subset ?_)
        intro z hz
        simp only [mem_setOf_eq] at hz
        simp only [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots zQll,
          Polynomial.IsRoot.def]
        exact hz
      exact measure_mono_null zQgw (hfin.measure_zero volume)
lemma zQ4m {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ):
    volume {H:zQ1 n | (1+V.1*(zQb H).1).det=0}=0:=by
  let flatEquiv:(Fin (n*n)->ℝ)≃ₗ[ℝ] zQ1 n:=
    { toFun:=fun x i j=>x (finProdFinEquiv (i,j))
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl
      invFun:=fun H k=>H (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv:=fun x=>by ext k;exact congr_arg x (finProdFinEquiv.apply_symm_apply k)
      right_inv:=fun H=>by ext i j;simp}
  let Xmat:Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n*n)) ℂ):=
    fun i j=>
      if i=j then MvPolynomial.X (finProdFinEquiv (i,i))
      else if i<j then
        MvPolynomial.X (finProdFinEquiv (i,j))+
          MvPolynomial.C Complex.I*MvPolynomial.X (finProdFinEquiv (j,i))
      else
        MvPolynomial.X (finProdFinEquiv (j,i))-
          MvPolynomial.C Complex.I*MvPolynomial.X (finProdFinEquiv (i,j))
  let Vmat:Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n*n)) ℂ):=
    V.1.map (MvPolynomial.C)
  let cI:MvPolynomial (Fin (n*n)) ℂ:=MvPolynomial.C Complex.I
  let Qmat:Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n*n)) ℂ):=
    (1-cI•Xmat)+Vmat*(1+cI•Xmat)
  let p:MvPolynomial (Fin (n*n)) ℂ:=Qmat.det
  have heval_X:∀ (x:Fin (n*n)->ℝ),
      Xmat.map (MvPolynomial.eval (fun k=>(x k:ℂ)))=
        zQ0 (flatEquiv x):=by
    intro x
    ext i j
    change MvPolynomial.eval (fun k=>(x k:ℂ)) (Xmat i j)=zQ0 (flatEquiv x) i j
    simp only [Xmat,zQ0,flatEquiv,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk]
    split_ifs<;>simp [mul_comm]
  have zQfs:∀ (x:Fin (n*n)->ℝ),
      MvPolynomial.eval (fun k=>(x k:ℂ)) p=
        ((1-Complex.I•zQ0 (flatEquiv x))+
          V.1*(1+Complex.I•zQ0 (flatEquiv x))).det:=by
    intro x
    dsimp only [p]
    rw [RingHom.map_det (MvPolynomial.eval (fun k=>(x k:ℂ))) Qmat]
    congr 1
    ext i j
    change MvPolynomial.eval (fun k=>(x k:ℂ)) (Qmat i j)=_
    simp only [Qmat,Vmat,cI,Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply,
      Matrix.smul_apply,Matrix.mul_apply,Matrix.map_apply,map_add,map_sub,map_sum,map_mul,
      MvPolynomial.eval_C,smul_eq_mul]
    have hX:=fun a b=>congr_fun (congr_fun (heval_X x) a) b
    simp only [Matrix.map_apply] at hX
    simp only [hX,apply_ite (MvPolynomial.eval (fun k=>(x k:ℂ))),map_one,map_zero]
  have zQc1:∀ H:zQ1 n,
      (1+V.1*(zQb H).1).det=0↔
        ((1-Complex.I•zQ0 H)+V.1*(1+Complex.I•zQ0 H)).det=0:=by
    intro H
    have zQjx:(1-Complex.I•zQ0 H).det≠0:=
      zQ4 (zQ3 H)
    have hfac:(1+V.1*(zQb H).1)*(1-Complex.I•zQ0 H)=
        (1-Complex.I•zQ0 H)+V.1*(1+Complex.I•zQ0 H):=by
      change (1+V.1*((1+Complex.I•zQ0 H)*(1-Complex.I•zQ0 H)⁻¹))*
          (1-Complex.I•zQ0 H)=_
      rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr zQjx),Matrix.mul_one]
    have hd:=congr_arg Matrix.det hfac
    rw [Matrix.det_mul] at hd
    rw [←hd,mul_eq_zero,or_iff_left zQjx]
  have zQnb:∃ x:Fin (n*n)->ℝ,MvPolynomial.eval (fun k=>(x k:ℂ)) p≠0:=by
    have hinj:Function.Injective (fun t:ℝ=>-((1-Complex.I*(t:ℂ))/(1+Complex.I*(t:ℂ)))):=by
      intro t₁ t₂ heq
      have h1:(1+Complex.I*(t₁:ℂ))≠0:=by
        intro h0
        have:=congr_arg Complex.re h0
        simp at this
      have h2:(1+Complex.I*(t₂:ℂ))≠0:=by
        intro h0
        have:=congr_arg Complex.re h0
        simp at this
      have heq':(1-Complex.I*(t₁:ℂ))/(1+Complex.I*(t₁:ℂ))=
          (1-Complex.I*(t₂:ℂ))/(1+Complex.I*(t₂:ℂ)):=neg_inj.mp heq
      rw [div_eq_div_iff h1 h2] at heq'
      have zQgy:2*Complex.I*((t₂:ℂ)-(t₁:ℂ))=0:=by linear_combination heq'
      have h2I:(2:ℂ)*Complex.I≠0:=mul_ne_zero two_ne_zero Complex.I_ne_zero
      have zQr:=eq_zero_of_ne_zero_of_mul_left_eq_zero h2I zQgy
      exact Complex.ofReal_injective (sub_eq_zero.mp zQr).symm
    have hinf:Set.Infinite (Set.range (fun t:ℝ=>-((1-Complex.I*(t:ℂ))/(1+Complex.I*(t:ℂ))))):=
      Set.infinite_range_of_injective hinj
    have hfin:(V.1.charpoly.roots.toFinset:Set ℂ).Finite:=Finset.finite_toSet _
    obtain ⟨z,⟨t,rfl⟩,zQlo⟩:=(hinf.diff hfin).nonempty
    have h1t:(1+Complex.I*(t:ℂ))≠0:=by
      intro h0;have:=congr_arg Complex.re h0;simp at this
    refine ⟨fun k=>if (finProdFinEquiv.symm k).1=(finProdFinEquiv.symm k).2 then t else 0,?_⟩
    rw [zQfs]
    have htoH:zQ0 (flatEquiv (fun k=>
        if (finProdFinEquiv.symm k).1=(finProdFinEquiv.symm k).2 then t else 0))=
        (t:ℂ)•(1:Matrix (Fin n) (Fin n) ℂ):=by
      ext i j
      simp only [flatEquiv,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,
        Equiv.symm_apply_apply,zQ0,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hne:i≠j:=ne_of_lt hlt
        have hne':j≠i:=ne_of_gt hlt
        simp [hne,hne',hlt]
      · simp
      · have hne:i≠j:=ne_of_gt hgt
        have hne':j≠i:=ne_of_lt hgt
        have hnot:¬i<j:=not_lt_of_gt hgt
        simp [hne,hne',hnot]
    rw [htoH]
    set lam:ℂ:=-((1-Complex.I*(t:ℂ))/(1+Complex.I*(t:ℂ)))
    have hmat:(1-Complex.I•((t:ℂ)•(1:Matrix (Fin n) (Fin n) ℂ)))+
        V.1*(1+Complex.I•((t:ℂ)•(1:Matrix (Fin n) (Fin n) ℂ)))=
        (1+Complex.I*(t:ℂ))•(V.1-lam•1):=by
      ext i j
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
        Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,smul_eq_mul,lam]
      field_simp [h1t]
      ring
    rw [hmat,Matrix.det_smul,Fintype.card_fin]
    refine mul_ne_zero (pow_ne_zero n h1t) ?_
    intro zQnc
    apply zQlo
    simp only [Finset.mem_coe,Multiset.mem_toFinset,
      Polynomial.mem_roots V.1.charpoly_monic.ne_zero,Polynomial.IsRoot.def]
    have hev:V.1.charpoly.eval lam=(lam•(1:Matrix (Fin n) (Fin n) ℂ)-V.1).det:=by
      rw [Matrix.eval_charpoly]
      congr 1
      ext i j
      simp [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply]
    rw [hev]
    have hneg:lam•(1:Matrix (Fin n) (Fin n) ℂ)-V.1=-(V.1-lam•1):=by abel
    rw [hneg,Matrix.det_neg,zQnc,mul_zero]
  have zQgz:=zQ24 p zQnb
  let S:Set (zQ1 n):={H | (1+V.1*(zQb H).1).det=0}
  have zQkx:MeasurableSet S:=by
    have hc:Continuous (fun H:zQ1 n=>(1+V.1*(zQb H).1).det):=
      zQh.comp (continuous_const.add
        (continuous_const.mul (continuous_subtype_val.comp (zQv n))))
    exact (isClosed_eq hc continuous_const).measurableSet
  have zQi9:volume (flatEquiv ⁻¹' S)=0:=by
    have hset:flatEquiv ⁻¹' S=
        {x:Fin (n*n)->ℝ | MvPolynomial.eval (fun k=>(x k:ℂ)) p=0}:=by
      ext x
      simp only [mem_preimage,S,mem_ofPred_eq,zQc1,zQfs]
    rw [hset]
    exact zQgz
  have zQia:Continuous flatEquiv:=flatEquiv.toLinearMap.continuous_of_finiteDimensional
  have zQjb:Continuous flatEquiv.symm:=flatEquiv.symm.toLinearMap.continuous_of_finiteDimensional
  let cle:(Fin (n*n)->ℝ)≃L[ℝ] zQ1 n:=
    { flatEquiv with
      continuous_toFun:=zQia
      continuous_invFun:=zQjb}
  have zQcc:Measure.map cle (volume:Measure (Fin (n*n)->ℝ)) S=0:=by
    rw [Measure.map_apply cle.continuous.measurable zQkx]
    exact zQi9
  have zQib:Measure.IsAddHaarMeasure (Measure.map cle (volume:Measure (Fin (n*n)->ℝ))):=
    cle.isAddHaarMeasure_map volume
  let K₀:TopologicalSpace.PositiveCompacts (zQ1 n):=
    ⟨⟨Metric.closedBall 0 1,isCompact_closedBall 0 1⟩,
      ⟨0,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩⟩
  have hu1:=Measure.addHaarMeasure_unique (volume:Measure (zQ1 n)) K₀
  have hu2:=Measure.addHaarMeasure_unique
    (Measure.map cle (volume:Measure (Fin (n*n)->ℝ))) K₀
  haveI:Measure.IsAddHaarMeasure (Measure.map cle (volume:Measure (Fin (n*n)->ℝ))):=zQib
  have zQh0:0<Measure.map cle (volume:Measure (Fin (n*n)->ℝ)) K₀:=
    isOpen_interior.measure_pos _ K₀.interior_nonempty |>.trans_le
      (measure_mono interior_subset)
  have zQh1:Measure.addHaarMeasure K₀ S=0:=by
    rw [hu2,Measure.smul_apply,smul_eq_mul,mul_eq_zero] at zQcc
    exact zQcc.resolve_left zQh0.ne'
  change volume S=0
  rw [hu1,Measure.smul_apply,zQh1,smul_zero]
def zQg {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ):Set (zQ1 n):=
 {H | (1+V.1*(zQb H).1).det≠0}
noncomputable def zQ2 {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ)
 (H:zQ1 n):zQ1 n:=
 zQ9 (zQa (V.1*(zQb H).1))
lemma zQ16 {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ):
    IsOpen (zQg V):=by
  have hc:Continuous (fun H:zQ1 n=>(1+V.1*(zQb H).1).det):=
    zQh.comp (continuous_const.add
      (continuous_const.mul (continuous_subtype_val.comp (zQv n))))
  exact isOpen_ne.preimage hc
lemma zQ2y {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ):
 volume (zQg V)ᶜ=0:=by
 simpa [zQg,compl_setOf] using zQ4m V
lemma zQz {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ)
 {H:zQ1 n} (hH:H∈zQg V):
 zQb (zQ2 V H)=V*zQb H:=by
 apply Subtype.ext
 have hdet:(V.1*(zQb H).1+1).det≠0:=by rwa [add_comm]
 have hU:V.1*(zQb H).1∈Matrix.unitaryGroup (Fin n) ℂ:=(V*zQb H).2
 have zQnd:(zQa (V.1*(zQb H).1)).IsHermitian:=
  zQ4u hU hdet
 change zQ6 (zQ0 (zQ9 (zQa (V.1*(zQb H).1))))=V.1*(zQb H).1
 rw [zQ3d zQnd,zQ5r hdet]
lemma zQ3q {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ)
 {H:zQ1 n} (hH:H∈zQg V):
 zQ2 V H∈zQg V⁻¹:=by
 change (1+V⁻¹.1*(zQb (zQ2 V H)).1).det≠0
 rw [zQz V hH]
 have hmul:V⁻¹.1*(V*zQb H).1=(zQb H).1:=by
  have:(V⁻¹*(V*zQb H)).1=(zQb H).1:=by rw [inv_mul_cancel_left]
  exact this
 rw [hmul,add_comm]
 change (zQ6 (zQ0 H)+1).det≠0
 rw [zQu (zQ3 H),Matrix.det_smul,Fintype.card_fin]
 refine mul_ne_zero (pow_ne_zero n two_ne_zero) ?_
 rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv']
 exact inv_ne_zero (zQ4 (zQ3 H))
lemma zQ25 {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ)
 {H:zQ1 n} (hH:H∈zQg V):
 zQ2 V⁻¹ (zQ2 V H)=H:=by
 change zQ9 (zQa (V⁻¹.1*(zQb (zQ2 V H)).1))=H
 rw [zQz V hH]
 have hmul:V⁻¹.1*(V*zQb H).1=(zQb H).1:=by
  have:(V⁻¹*(V*zQb H)).1=(zQb H).1:=by rw [inv_mul_cancel_left]
  exact this
 rw [hmul]
 change zQ9 (zQa (zQ6 (zQ0 H)))=H
 rw [zQ2w (zQ3 H),zQ1f]
lemma zQ8j {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ):
 zQ2 V '' zQg V=zQg V⁻¹:=by
 ext K
 constructor
 · rintro ⟨H,hH,rfl⟩
   exact zQ3q V hH
 · intro hK
   refine ⟨zQ2 V⁻¹ K,?_,?_⟩
   · simpa [inv_inv] using zQ3q V⁻¹ hK
   · simpa [inv_inv] using zQ25 V⁻¹ hK
lemma zQ8k {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ):
 Set.InjOn (zQ2 V) (zQg V):=by
 intro H₁ hH₁ H₂ hH₂ heq
 have h:=congr_arg (zQ2 V⁻¹) heq
 rwa [zQ25 V hH₁,zQ25 V hH₂] at h
lemma zQ4v {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ):
 ContinuousOn (zQ2 V) (zQg V):=by
 unfold zQ2 zQa
 refine (zQ3p n).comp_continuousOn ?_
 refine ContinuousOn.const_smul ?_ (-Complex.I)
 have hU:Continuous (fun H:zQ1 n=>V.1*(zQb H).1):=
  continuous_const.mul (continuous_subtype_val.comp (zQv n))
 refine (hU.sub continuous_const).continuousOn.mul ?_
 refine zQ14.comp (hU.add continuous_const).continuousOn ?_
 intro H hH
 change (V.1*(zQb H).1+1).det≠0
 rwa [add_comm]
noncomputable def zQw {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ)
 (H:zQ1 n):Matrix (Fin n) (Fin n) ℂ:=
 (1-Complex.I•zQ0 (zQ2 V H))*V.1*(1-Complex.I•zQ0 H)⁻¹
lemma zQ47 {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ)
    {H:zQ1 n} (hH:H∈zQg V):
    (zQw V H)ᴴ=(1-Complex.I•zQ0 H)⁻¹*(1-Complex.I•zQ0 (zQ2 V H)):=by
  set Hm:=zQ0 H
  set Km:=zQ0 (zQ2 V H)
  have hHm:Hm.IsHermitian:=zQ3 H
  have hKm:Km.IsHermitian:=zQ3 (zQ2 V H)
  have zQlp:IsUnit (1+Complex.I•Hm).det:=
    isUnit_iff_ne_zero.mpr (zQ29 hHm)
  have zQlq:IsUnit (1-Complex.I•Km).det:=
    isUnit_iff_ne_zero.mpr (zQ4 hKm)
  have hCK:zQ6 Km=V.1*zQ6 Hm:=congr_arg Subtype.val (zQz V hH)
  have hrel :V.1ᴴ*(1+Complex.I•Km)=(1+Complex.I•Hm)*(1-Complex.I•Hm)⁻¹*(1-Complex.I•Km):=by
    have hV:V.1ᴴ*V.1=1:=Matrix.mem_unitaryGroup_iff'.mp V.2
    have h1:V.1ᴴ*((1+Complex.I•Km)*(1-Complex.I•Km)⁻¹)*(1-Complex.I•Km)=
        V.1ᴴ*(V.1*((1+Complex.I•Hm)*(1-Complex.I•Hm)⁻¹))*(1-Complex.I•Km):=
      congr_arg (fun M=>V.1ᴴ*M*(1-Complex.I•Km)) hCK
    calc V.1ᴴ*(1+Complex.I•Km)
        =V.1ᴴ*(1+Complex.I•Km)*((1-Complex.I•Km)⁻¹*(1-Complex.I•Km)):=by
            rw [Matrix.nonsing_inv_mul _ zQlq,Matrix.mul_one]
      _=V.1ᴴ*((1+Complex.I•Km)*(1-Complex.I•Km)⁻¹)*(1-Complex.I•Km):=by
            simp only [Matrix.mul_assoc]
      _=V.1ᴴ*(V.1*((1+Complex.I•Hm)*(1-Complex.I•Hm)⁻¹))*(1-Complex.I•Km):=h1
      _=(V.1ᴴ*V.1)*((1+Complex.I•Hm)*(1-Complex.I•Hm)⁻¹)*(1-Complex.I•Km):=by
            simp only [Matrix.mul_assoc]
      _=(1+Complex.I•Hm)*(1-Complex.I•Hm)⁻¹*(1-Complex.I•Km):=by
            rw [hV,Matrix.one_mul]
  unfold zQw
  rw [conjTranspose_mul,conjTranspose_mul,Matrix.conjTranspose_nonsing_inv]
  have zQlr:(1-Complex.I•Hm)ᴴ=1+Complex.I•Hm:=by
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,hHm.eq,
      RCLike.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add]
  have zQls:(1-Complex.I•Km)ᴴ=1+Complex.I•Km:=by
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_smul,hKm.eq,
      RCLike.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add]
  rw [zQlr,zQls,hrel]
  calc (1 +Complex.I•Hm)⁻¹*((1+Complex.I•Hm)*(1-Complex.I•Hm)⁻¹*(1-Complex.I•Km))
      =((1+Complex.I•Hm)⁻¹*(1+Complex.I•Hm))*(1-Complex.I•Hm)⁻¹*(1-Complex.I•Km):=by
          simp only [Matrix.mul_assoc]
    _=(1-Complex.I•Hm)⁻¹*(1-Complex.I•Km):=by
          rw [Matrix.nonsing_inv_mul _ zQlp,Matrix.one_mul]
lemma zQ77 {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ)
    {H X:zQ1 n} (hH:H∈zQg V) (hHX:H+X∈zQg V):
    zQ0 (zQ2 V (H+X))-zQ0 (zQ2 V H)=
      zQw V H*zQ0 X*
        ((1-Complex.I•zQ0 (H+X))⁻¹*(1-Complex.I•zQ0 (zQ2 V (H+X)))):=by
  set Hm:=zQ0 H
  set Xm:=zQ0 X
  set HXm:=zQ0 (H+X)
  set Km:=zQ0 (zQ2 V H)
  set KXm:=zQ0 (zQ2 V (H+X))
  have zQky:HXm=Hm+Xm:=zQ67 H X
  have hHm:Hm.IsHermitian:=zQ3 H
  have hHXm:HXm.IsHermitian:=zQ3 (H+X)
  have hKm:Km.IsHermitian:=zQ3 (zQ2 V H)
  have hKXm:KXm.IsHermitian:=zQ3 (zQ2 V (H+X))
  have zQne:IsUnit (1-Complex.I•Hm).det:=isUnit_iff_ne_zero.mpr (zQ4 hHm)
  have zQlv:IsUnit (1-Complex.I•HXm).det:=isUnit_iff_ne_zero.mpr (zQ4 hHXm)
  have zQnf:IsUnit (1-Complex.I•Km).det:=isUnit_iff_ne_zero.mpr (zQ4 hKm)
  have zQlw:IsUnit (1-Complex.I•KXm).det:=isUnit_iff_ne_zero.mpr (zQ4 hKXm)
  set U:=V.1*zQ6 Hm
  set UX:=V.1*zQ6 HXm
  have zQng:U=zQ6 Km:=(congr_arg Subtype.val (zQz V hH)).symm
  have zQlx:UX=zQ6 KXm:=(congr_arg Subtype.val (zQz V hHX)).symm
  have zQb8:(U+1)⁻¹=(2⁻¹:ℂ)•(1-Complex.I•Km):=by
    rw [zQng,zQu hKm]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ two_ne_zero,one_smul,
      Matrix.nonsing_inv_mul _ zQnf]
  have zQ9f:(UX+1)⁻¹=(2⁻¹:ℂ)•(1-Complex.I•KXm):=by
    rw [zQlx,zQu hKXm]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ two_ne_zero,one_smul,
      Matrix.nonsing_inv_mul _ zQlw]
  have zQly:IsUnit (U+1).det:=by
    rw [isUnit_iff_ne_zero,add_comm];exact hH
  have zQkz:IsUnit (UX+1).det:=by
    rw [isUnit_iff_ne_zero,add_comm];exact hHX
  have zQcd:∀ {P Q:Matrix (Fin n) (Fin n) ℂ},IsUnit P.det->IsUnit Q.det->
      Q⁻¹-P⁻¹=P⁻¹*(P-Q)*Q⁻¹:=fun {P Q} hP hQ=>by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.nonsing_inv_mul _ hP,Matrix.one_mul,
      Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hQ,Matrix.mul_one]
  have zQlz:zQ6 HXm-zQ6 Hm=
      (2*Complex.I)•((1-Complex.I•Hm)⁻¹*Xm*(1-Complex.I•HXm)⁻¹):=by
    have h1:zQ6 HXm-zQ6 Hm=(zQ6 HXm+1)-(zQ6 Hm+1):=by abel
    rw [h1,zQu hHXm,zQu hHm,<-smul_sub,
      zQcd zQne zQlv]
    have zQr:(1-Complex.I•Hm)-(1-Complex.I•HXm)=Complex.I•Xm:=by
      rw [zQky,smul_add];abel
    rw [zQr,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  have zQm0:UX-U=
      (2*Complex.I)•(V.1*(1-Complex.I•Hm)⁻¹*Xm*(1-Complex.I•HXm)⁻¹):=by
    change V.1*zQ6 HXm-V.1*zQ6 Hm=_
    rw [←Matrix.mul_sub,zQlz,Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have zQnh:Km=(-Complex.I)•1+(2*Complex.I)•(U+1)⁻¹:=by
    rw [zQb8,smul_smul]
    have h2:(2*Complex.I)*2⁻¹=Complex.I:=by ring
    rw [h2,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,neg_smul]
    abel
  have zQm1:KXm=(-Complex.I)•1+(2*Complex.I)•(UX+1)⁻¹:=by
    rw [zQ9f,smul_smul]
    have h2:(2*Complex.I)*2⁻¹=Complex.I:=by ring
    rw [h2,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,neg_smul]
    abel
  have zQm2:KXm-Km=(-2*Complex.I)•((U+1)⁻¹*(UX-U)*(UX+1)⁻¹):=by
    rw [zQm1,zQnh]
    have h1:((-Complex.I)•(1:Matrix (Fin n) (Fin n) ℂ)+(2*Complex.I)•(UX+1)⁻¹)-
        ((-Complex.I)•1+(2*Complex.I)•(U+1)⁻¹)=
        (2*Complex.I)•((UX+1)⁻¹-(U+1)⁻¹):=by
      rw [smul_sub];abel
    rw [h1,zQcd zQly zQkz]
    have h2:(U+1)-(UX+1)=-(UX-U):=by abel
    rw [h2,Matrix.mul_neg,Matrix.neg_mul,smul_neg,<-neg_smul]
    congr 1
    ring
  rw [zQm2,zQm0,zQb8,zQ9f]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  have zQm3:(-2*Complex.I)*(2⁻¹*(2*Complex.I*2⁻¹))=1:=by
    calc (-2*Complex.I)*(2⁻¹*(2*Complex.I*2⁻¹))
        =-(Complex.I*Complex.I)*(2*2⁻¹)*(2*2⁻¹):=by ring
      _=1:=by rw [Complex.I_mul_I];norm_num
  rw [zQm3,one_smul]
  unfold zQw
  simp only [Matrix.mul_assoc]
  rfl
lemma zQ59 {n : ℕ} (V :Matrix.unitaryGroup (Fin n) ℂ)
    {H:zQ1 n} (hH:H∈zQg V):
    HasFDerivAt (zQ2 V) (zQ1l (zQw V H)).toContinuousLinearMap H:=by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set A:=zQw V H
  let Mfun:zQ1 n->Matrix (Fin n) (Fin n) ℂ:=fun X=>
    (1-Complex.I•zQ0 (H+X))⁻¹*(1-Complex.I•zQ0 (zQ2 V (H+X)))-
      (1-Complex.I•zQ0 H)⁻¹*(1-Complex.I•zQ0 (zQ2 V H))
  have hM0:Mfun 0=0:=by simp [Mfun]
  have zQm4:ContinuousAt Mfun 0:=by
    have hadd:ContinuousAt (fun X:zQ1 n=>H+X) 0:=
      (continuous_const.add continuous_id).continuousAt
    have hT:ContinuousAt (fun X:zQ1 n=>zQ2 V (H+X)) 0:=by
      have h1:ContinuousAt (zQ2 V) (H+0):=
        (zQ4v V).continuousAt ((zQ16 V).mem_nhds (by simpa using hH))
      exact h1.comp hadd
    have zQ8:ContinuousAt (fun X:zQ1 n=>(1-Complex.I•zQ0 (H+X))⁻¹) 0:=by
      have hc:Continuous (fun X:zQ1 n=>(1:Matrix (Fin n) (Fin n) ℂ)-
          Complex.I•zQ0 (H+X)):=
        continuous_const.sub (Continuous.const_smul ((zQ1j n).comp
          (continuous_const.add continuous_id)) Complex.I)
      exact (zQ14.comp_continuous hc
        (fun X=>zQ4 (zQ3 (H+X)))).continuousAt
    have hK:ContinuousAt (fun X:zQ1 n=>
        (1:Matrix (Fin n) (Fin n) ℂ)-Complex.I•zQ0 (zQ2 V (H+X))) 0:=
      continuousAt_const.sub (((zQ1j n).continuousAt.comp hT).const_smul Complex.I)
    exact (zQ8.mul hK).sub continuousAt_const
  have zQh2:Tendsto Mfun (𝓝 0) (𝓝 0):=by
    simpa [hM0] using zQm4.tendsto
  let C:ℝ:=∑ a:Fin n,∑ b:Fin n,2* ‖A a b‖ +1
  have zQpz:0<C:=by
    have:0<=∑ a:Fin n,∑ b:Fin n,2* ‖A a b‖ :=
      Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>by positivity
    linarith
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have zQni:∀ᶠ X in 𝓝 (0:zQ1 n),H+X∈zQg V:=by
    have hadd:ContinuousAt (fun X:zQ1 n=>H+X) 0:=
      (continuous_const.add continuous_id).continuousAt
    exact hadd.eventually ((zQ16 V).mem_nhds (by simpa using hH))
  have zQm5:∀ᶠ X in 𝓝 (0:zQ1 n),∀ a b:Fin n,
      ‖Mfun X a b‖ <=ε/(C*((n:ℝ)+1)):=by
    have hδ:0<ε/(C*((n:ℝ)+1)):=by positivity
    have hall:∀ a b:Fin n,∀ᶠ X in 𝓝 (0:zQ1 n),
        ‖Mfun X a b‖ <ε/(C*((n:ℝ)+1)):=by
      intro a b
      have hcomp:Tendsto (fun X=>Mfun X a b) (𝓝 0) (𝓝 0):=by
        have h1:Continuous (fun M:Matrix (Fin n) (Fin n) ℂ=>M a b):=
          (continuous_apply b).comp (continuous_apply a)
        exact h1.continuousAt.tendsto.comp zQh2
      have hev:=(tendsto_iff_norm_sub_tendsto_zero.mp hcomp).eventually (Iio_mem_nhds hδ)
      simpa using hev
    have hfin:∀ᶠ X in 𝓝 (0:zQ1 n),∀ p:Fin n×Fin n,
        ‖Mfun X p.1 p.2‖ <ε/(C*((n:ℝ)+1)):=
      Filter.eventually_all.mpr fun p=>hall p.1 p.2
    filter_upwards [hfin] with X hX a b
    exact (hX (a,b)).le
  filter_upwards [zQni,zQm5] with X hHX zQl0
  have zQgy:zQ2 V (H+X)-zQ2 V H-
      (zQ1l A).toContinuousLinearMap X=zQ9 (A*zQ0 X*Mfun X):=by
    change zQ2 V (H+X)-zQ2 V H-zQ9 (A*zQ0 X*Aᴴ)=_
    have h1:zQ2 V (H+X)-zQ2 V H=
        zQ9 (zQ0 (zQ2 V (H+X))-zQ0 (zQ2 V H)):=by
      rw [zQ73,zQ1f,zQ1f]
    rw [h1,<-zQ73,zQ77 V hH hHX,zQ47 V hH,
       <-Matrix.mul_sub]
  rw [zQgy]
  have zQh3:∀ a b:Fin n, ‖zQ0 X a b‖ <=2* ‖X‖ :=by
    intro a b
    have hle:∀ i j:Fin n, ‖X i j‖ <= ‖X‖ :=fun i j=>
      (norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)
    simp only [zQ0]
    split_ifs
    · have:=hle a a;rw [Complex.norm_real];linarith [norm_nonneg X]
    · calc ‖(X a b:ℂ)+(X b a:ℂ)*Complex.I‖
           <= ‖(X a b:ℂ)‖ + ‖(X b a:ℂ)*Complex.I‖ :=norm_add_le _ _
        _= ‖X a b‖ + ‖X b a‖ :=by simp [Complex.norm_real]
        _<= ‖X‖ + ‖X‖ :=add_le_add (hle a b) (hle b a)
        _=2* ‖X‖ :=by ring
    · calc ‖(X b a:ℂ)-(X a b:ℂ)*Complex.I‖
           <= ‖(X b a:ℂ)‖ + ‖(X a b:ℂ)*Complex.I‖ :=norm_sub_le _ _
        _= ‖X b a‖ + ‖X a b‖ :=by simp [Complex.norm_real]
        _<= ‖X‖ + ‖X‖ :=add_le_add (hle b a) (hle a b)
        _=2* ‖X‖ :=by ring
  have zQce : ∀ i j : Fin n, ‖(A*zQ0 X*Mfun X) i j‖ <=ε* ‖X‖ :=by
    intro i j
    have hmul:(A*zQ0 X*Mfun X) i j=
        ∑ c:Fin n,∑ b:Fin n,A i b*zQ0 X b c*Mfun X c j:=by
      simp only [Matrix.mul_apply,Finset.sum_mul]
    rw [hmul]
    calc ‖∑ c : Fin n,∑ b:Fin n,A i b*zQ0 X b c*Mfun X c j‖
         <=∑ c:Fin n, ‖∑ b:Fin n,A i b*zQ0 X b c*Mfun X c j‖ :=norm_sum_le _ _
      _ ≤ ∑ c:Fin n,∑ b:Fin n, ‖A i b*zQ0 X b c*Mfun X c j‖ :=
            Finset.sum_le_sum fun c _=>norm_sum_le _ _
      _ ≤ ∑ c :Fin n,∑ b:Fin n, ‖A i b‖ *(2* ‖X‖)*(ε/(C*((n:ℝ)+1))):=by
            refine Finset.sum_le_sum fun c _=>Finset.sum_le_sum fun b _=>?_
            rw [norm_mul,norm_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (zQh3 b c) (norm_nonneg _))
              (zQl0 c j) (norm_nonneg _) (by positivity)
      _=(n:ℝ)*((∑ b:Fin n,2* ‖A i b‖)*(ε/(C*((n:ℝ)+1)))* ‖X‖):=by
            simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
            have zQm6:∑ b:Fin n, ‖A i b‖ *(2* ‖X‖)*(ε/(C*((n:ℝ)+1)))=
                (∑ b:Fin n,2* ‖A i b‖)*(ε/(C*((n:ℝ)+1)))* ‖X‖ :=by
              rw [Finset.sum_mul,Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _=>by ring
            rw [zQm6]
      _ ≤ 1 * (ε* ‖X‖):=by
            have zQpy:∑ b:Fin n,2* ‖A i b‖ <=C:=by
              have h1:∑ b:Fin n,2* ‖A i b‖ <=∑ a:Fin n,∑ b:Fin n,2* ‖A a b‖ :=
                Finset.single_le_sum (f:=fun a:Fin n=>∑ b:Fin n,2* ‖A a b‖)
                  (fun a _=>Finset.sum_nonneg fun _ _=>by positivity) (Finset.mem_univ i)
              linarith
            have hrat :(n:ℝ)*((∑ b:Fin n,2* ‖A i b‖)*(ε/(C*((n:ℝ)+1))))<=ε:=by
              have hn1:(0:ℝ)<(n:ℝ)+1:=by positivity
              have zQ1w:(n:ℝ)*(∑ b:Fin n,2* ‖A i b‖)<=C*((n:ℝ)+1):=by
                have hnn:0<=∑ b:Fin n,2* ‖A i b‖ :=
                  Finset.sum_nonneg fun _ _=>by positivity
                nlinarith
              calc (n :ℝ)*((∑ b:Fin n,2* ‖A i b‖)*(ε/(C*((n:ℝ)+1))))
                  =((n:ℝ)*(∑ b:Fin n,2* ‖A i b‖))/(C*((n:ℝ)+1))*ε:=by ring
                _ ≤ 1 *ε:=by
                      refine mul_le_mul_of_nonneg_right ?_ hε.le
                      exact (div_le_one (by positivity)).mpr zQ1w
                _=ε:=one_mul ε
            have hre:(n:ℝ)*((∑ b:Fin n,2* ‖A i b‖)*(ε/(C*((n:ℝ)+1)))* ‖X‖)=
                ((n:ℝ)*((∑ b:Fin n,2* ‖A i b‖)*(ε/(C*((n:ℝ)+1)))))* ‖X‖ :=by ring
            rw [hre,one_mul]
            exact mul_le_mul_of_nonneg_right hrat (norm_nonneg X)
      _=ε* ‖X‖ :=one_mul _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  simp only [zQ9]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (zQce i j)
  · exact (Complex.abs_im_le_norm _).trans (zQce j i)
lemma zQ6s {n:ℕ} (V:Matrix.unitaryGroup (Fin n) ℂ)
    {H:zQ1 n} (_hH:H∈zQg V):
    |(zQ1l (zQw V H)).toContinuousLinearMap.det| *
      zQc (zQ2 V H)=zQc H:=by
  have zQc1:(zQ1l (zQw V H)).toContinuousLinearMap.det=
      LinearMap.det (zQ1l (zQw V H)):=rfl
  rw [zQc1,zQ9g]
  unfold zQw zQc
  have hHm:=zQ3 H
  have hKm:=zQ3 (zQ2 V H)
  have zQm7: ‖V.1.det‖ =1:=by
    have hVu:=Matrix.det_of_mem_unitary V.2
    have hmul:V.1.det*star V.1.det=1:=hVu.2
    have hsq: ‖V.1.det‖ ^2=1:=by
      have hre:=congr_arg Complex.re hmul
      rw [RCLike.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg V.1.det]
  have zQh4: ‖((1-Complex.I•zQ0 (zQ2 V H))*V.1*
      (1-Complex.I•zQ0 H)⁻¹).det‖ ^2=
      ((1+(zQ0 (zQ2 V H))^2).det).re*
      (((1+(zQ0 H)^2).det).re)⁻¹:=by
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv',
      norm_mul,norm_mul,zQm7,mul_one,norm_inv,mul_pow,inv_pow,
      zQ2a hKm,zQ2a hHm]
  rw [pow_mul,zQh4,mul_pow]
  have zQh0:((1+(zQ0 (zQ2 V H))^2).det).re≠0:=
    ne_of_gt (zQ21 hKm)
  calc ((1+zQ0 (zQ2 V H)^2).det.re^n*
        (((1+zQ0 H^2).det.re)⁻¹)^n)*
        (((1+zQ0 (zQ2 V H)^2).det.re)⁻¹)^n
      = (((1+zQ0 (zQ2 V H)^2).det.re*
          ((1+zQ0 (zQ2 V H)^2).det.re)⁻¹)^n)*
        (((1+zQ0 H^2).det.re)⁻¹)^n:=by rw [mul_pow];ring
    _=(((1+zQ0 H^2).det.re)⁻¹)^n:=by rw [mul_inv_cancel₀ zQh0,one_pow,one_mul]
lemma zQ1g (n:ℕ):
    Measure.IsMulLeftInvariant (zQ7 n):=by
  constructor
  intro V
  ext s hs
  rw [Measure.map_apply (continuous_mul_left V).measurable hs]
  unfold zQ7
  have zQ4s:Measurable (zQb (n:=n)):=(zQv n).measurable
  rw [Measure.map_apply zQ4s ((continuous_mul_left V).measurable hs),
    Measure.map_apply zQ4s hs,
    withDensity_apply _ (zQ4s ((continuous_mul_left V).measurable hs)),
    withDensity_apply _ (zQ4s hs)]
  have zQfi:
      ∫⁻ H in zQb ⁻¹' ((V*·) ⁻¹' s),ENNReal.ofReal (zQc H) ∂volume=
      ∫⁻ H in zQg V,
        (s.indicator (fun _=>(1:ENNReal)) (V*zQb H))*
          ENNReal.ofReal (zQc H) ∂volume:=by
    rw [←lintegral_indicator (zQ4s ((continuous_const_mul V).measurable hs)),
       <-setLIntegral_univ]
    have zQh5:(Set.univ:Set (zQ1 n))=ᵐ[volume] zQg V:=by
      rw [ae_eq_set]
      exact ⟨by simpa [Set.sdiff_eq,univ_inter] using zQ2y V,by simp⟩
    rw [setLIntegral_congr zQh5]
    refine setLIntegral_congr_fun (zQ16 V).measurableSet ?_
    intro H _
    by_cases hmem:V*zQb H∈s<;>simp [hmem]
  have zQfj:
      ∫⁻ K in zQb ⁻¹' s,ENNReal.ofReal (zQc K) ∂volume=
      ∫⁻ K in zQg V⁻¹,
        (s.indicator (fun _=>(1:ENNReal)) (zQb K))*
          ENNReal.ofReal (zQc K) ∂volume:=by
    rw [←lintegral_indicator (zQ4s hs),<-setLIntegral_univ]
    have zQh5:(Set.univ:Set (zQ1 n))=ᵐ[volume] zQg V⁻¹:=by
      rw [ae_eq_set]
      exact ⟨by simpa [Set.sdiff_eq,univ_inter] using zQ2y V⁻¹,by simp⟩
    rw [setLIntegral_congr zQh5]
    refine setLIntegral_congr_fun (zQ16 V⁻¹).measurableSet ?_
    intro K _
    by_cases hmem:zQb K∈s<;>simp [hmem]
  rw [zQfi,zQfj,<-zQ8j V]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (zQ16 V).measurableSet
    (fun H hH=>(zQ59 V hH).hasFDerivWithinAt) (zQ8k V)]
  refine setLIntegral_congr_fun (zQ16 V).measurableSet ?_
  intro H hH
  dsimp only
  rw [zQz V hH,mul_left_comm,<-ENNReal.ofReal_mul (abs_nonneg _),
    zQ6s V hH]
lemma zQ2z (n:ℕ):
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ:Set (Matrix (Fin n) (Fin n) ℂ)):=by
  have zQl1:IsClosed (Matrix.unitaryGroup (Fin n) ℂ:Set (Matrix (Fin n) (Fin n) ℂ)):=by
    have heq:(Matrix.unitaryGroup (Fin n) ℂ:Set (Matrix (Fin n) (Fin n) ℂ))=
        {U | U*Uᴴ=1}:=by
      ext U
      exact Matrix.mem_unitaryGroup_iff
    rw [heq]
    have zQ1r:Continuous (fun U:Matrix (Fin n) (Fin n) ℂ=>Uᴴ):=by
      refine continuous_pi fun i=>continuous_pi fun j=>?_
      exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq (continuous_id.mul zQ1r) continuous_const
  have hbox:IsCompact
      (Set.univ.pi (fun _:Fin n=>Set.univ.pi (fun _:Fin n=>Metric.closedBall (0:ℂ) 1))):=
    isCompact_univ_pi fun _=>isCompact_univ_pi fun _=>isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset zQl1 ?_
  intro (U:Matrix (Fin n) (Fin n) ℂ) hU i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  have hUU:(U*Uᴴ) i i=1:=by
    have h1:=Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.star_eq_conjTranspose] at h1
    have:=congr_fun (congr_fun h1 i) i
    simpa [Matrix.one_apply] using this
  have hsum:∑ k:Fin n, ‖U i k‖ ^2=1:=by
    have hre:=congr_arg Complex.re hUU
    simp only [Matrix.mul_apply,conjTranspose_apply,RCLike.star_def,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.one_re] at hre
    rw [←Complex.ofReal_sum,Complex.ofReal_re] at hre
    exact hre
  have hsq: ‖U i j‖ ^2<=1:=by
    calc ‖U i j‖ ^2<=∑ k:Fin n, ‖U i k‖ ^2:=
          Finset.single_le_sum (fun k _=>sq_nonneg ‖U i k‖) (Finset.mem_univ j)
      _=1:=hsum
  nlinarith [norm_nonneg (U i j)]
lemma zQf (n:ℕ):
 CompactSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 isCompact_iff_compactSpace.mp (zQ2z n)
lemma zQ2l (n:ℕ):
    0<zQ7 n Set.univ∧zQ7 n Set.univ<⊤:=by
  have:CompactSpace (Matrix.unitaryGroup (Fin n) ℂ):=zQf n
  have:Measure.IsMulLeftInvariant (zQ7 n):=zQ1g n
  let W:Set (Matrix.unitaryGroup (Fin n) ℂ):={U | (U.1+1).det≠0}
  have zQl2:IsOpen W:=
    isOpen_ne.preimage (zQh.comp (continuous_subtype_val.add continuous_const))
  let invMap:Matrix.unitaryGroup (Fin n) ℂ->zQ1 n:=
    fun U=>zQ9 (zQa U.1)
  have zQic:ContinuousOn invMap W:=by
    unfold invMap zQa
    refine (zQ3p n).comp_continuousOn ?_
    refine ContinuousOn.const_smul ?_ (-Complex.I)
    refine (continuous_subtype_val.sub continuous_const).continuousOn.mul ?_
    refine zQ14.comp (continuous_subtype_val.add continuous_const).continuousOn ?_
    intro U hU;exact hU
  let W₀:Set (Matrix.unitaryGroup (Fin n) ℂ):=W∩invMap ⁻¹' Metric.ball 0 1
  have hW₀_open:IsOpen W₀:=zQic.isOpen_inter_preimage zQl2 Metric.isOpen_ball
  have zQm8:(1:Matrix.unitaryGroup (Fin n) ℂ)∈W₀:=by
    refine ⟨?_,?_⟩
    · change ((1:Matrix (Fin n) (Fin n) ℂ)+1).det≠0
      have h2:(1:Matrix (Fin n) (Fin n) ℂ)+1=(2:ℂ)•1:=by
        ext i j;simp [two_mul]
      rw [h2,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
      exact pow_ne_zero n two_ne_zero
    · change zQ9 (zQa (1:Matrix (Fin n) (Fin n) ℂ))∈Metric.ball 0 1
      have hci:zQa (1:Matrix (Fin n) (Fin n) ℂ)=0:=by
        simp [zQa]
      have hf0:zQ9 (0:Matrix (Fin n) (Fin n) ℂ)=0:=by
        ext i j;simp [zQ9]
      rw [hci,hf0]
      exact Metric.mem_ball_self zero_lt_one
  have hpre_W₀:zQb ⁻¹' W₀=Metric.ball (0:zQ1 n) 1:=by
    ext H
    simp only [mem_preimage,W₀,W,mem_inter_iff,mem_ofPred_eq,invMap]
    have zQm9:((zQb H).1+1).det≠0:=by
      change (zQ6 (zQ0 H)+1).det≠0
      rw [zQu (zQ3 H),Matrix.det_smul,Fintype.card_fin]
      refine mul_ne_zero (pow_ne_zero n two_ne_zero) ?_
      rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv']
      exact inv_ne_zero (zQ4 (zQ3 H))
    have zQma:zQ9 (zQa (zQb H).1)=H:=by
      change zQ9 (zQa (zQ6 (zQ0 H)))=H
      rw [zQ2w (zQ3 H),zQ1f]
    simp [zQm9,zQma]
  have hW₀_meas:zQ7 n W₀=
      ∫⁻ H in Metric.ball (0:zQ1 n) 1,ENNReal.ofReal (zQc H) ∂volume:=by
    unfold zQ7
    rw [Measure.map_apply (zQv n).measurable hW₀_open.measurableSet,
      withDensity_apply _ ((zQv n).measurable hW₀_open.measurableSet),hpre_W₀]
  have hW₀_lt_top:zQ7 n W₀<⊤:=by
    rw [hW₀_meas]
    calc ∫⁻ H in Metric.ball (0:zQ1 n) 1,ENNReal.ofReal (zQc H) ∂volume
         <=∫⁻ _ in Metric.ball (0:zQ1 n) 1,(1:ENNReal) ∂volume:=by
            refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun H _=>?_
            rw [←ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (zQ76 H)
      _=volume (Metric.ball (0:zQ1 n) 1):=by simp
      _<⊤:=measure_ball_lt_top
  have hW₀_pos:0<zQ7 n W₀:=by
    rw [hW₀_meas]
    have zQl3:Measurable (fun H:zQ1 n=>ENNReal.ofReal (zQc H)):=
      ENNReal.measurable_ofReal.comp (zQ2x n).measurable
    rw [setLIntegral_pos_iff zQl3]
    have zQid:0<volume (Metric.ball (0:zQ1 n) 1):=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have zQr:Metric.ball (0:zQ1 n) 1⊆
        (Function.support fun H:zQ1 n=>ENNReal.ofReal (zQc H))∩Metric.ball 0 1:=by
      intro H hH
      exact ⟨(ENNReal.ofReal_pos.mpr (zQag H)).ne',hH⟩
    exact zQid.trans_le (measure_mono zQr)
  constructor
  · exact hW₀_pos.trans_le (measure_mono (subset_univ W₀))
  · have hcov:(Set.univ:Set (Matrix.unitaryGroup (Fin n) ℂ))⊆
        ⋃ V:Matrix.unitaryGroup (Fin n) ℂ,(V⁻¹*·) ⁻¹' W₀:=by
      intro U _
      simp only [mem_iUnion,mem_preimage]
      exact ⟨U,by simpa using zQm8⟩
    obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover
      (fun V:Matrix.unitaryGroup (Fin n) ℂ=>(V⁻¹*·) ⁻¹' W₀)
      (fun V=>hW₀_open.preimage (continuous_const_mul V⁻¹)) hcov
    calc zQ7 n Set.univ
         <=zQ7 n (⋃ V∈t,(V⁻¹*·) ⁻¹' W₀):=measure_mono ht
      _<=∑ V∈t,zQ7 n ((V⁻¹*·) ⁻¹' W₀):=measure_biUnion_finset_le _ _
      _ = ∑ _∈t,zQ7 n W₀:=by
            refine Finset.sum_congr rfl fun V _=>?_
            exact measure_preimage_mul (zQ7 n) V⁻¹ W₀
      _<⊤:=ENNReal.sum_lt_top.mpr fun _ _=>hW₀_lt_top
noncomputable def zQ1v (n:ℕ):Measure (Matrix.unitaryGroup (Fin n) ℂ):=
 (zQ7 n Set.univ)⁻¹•zQ7 n
lemma zQ3c (n:ℕ):
 IsProbabilityMeasure (zQ1v n):=by
 constructor
 have ⟨hpos,hlt⟩:=zQ2l n
 simp only [zQ1v,Measure.smul_apply,smul_eq_mul]
 exact ENNReal.inv_mul_cancel hpos.ne' hlt.ne
lemma zQ3o (n:ℕ):
 Measure.IsMulLeftInvariant (zQ1v n):=by
 have:Measure.IsMulLeftInvariant (zQ7 n):=zQ1g n
 constructor
 intro V
 unfold zQ1v
 rw [Measure.map_smul,Measure.IsMulLeftInvariant.map_mul_left_eq_self]
lemma zQ34 {G:Type*} [Group G] [TopologicalSpace G]
 [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
 {m₁ m₂:MeasurableSpace G} (hm:m₁=m₂)
 [hm₂:@BorelSpace G _ m₂]
 (μ₁:@Measure G m₁) [@IsProbabilityMeasure G m₁ μ₁] [@Measure.IsMulLeftInvariant G m₁ _ μ₁]
 (μ₂:@Measure G m₂) [@IsProbabilityMeasure G m₂ μ₂] [@Measure.IsMulLeftInvariant G m₂ _ μ₂]:
 ∀ s,@MeasurableSet G m₂ s->μ₂ s=μ₁ s:=by
 subst hm
 let K₀:TopologicalSpace.PositiveCompacts G:=⊤
 have h1:=Measure.haarMeasure_unique μ₁ K₀
 have h2:=Measure.haarMeasure_unique μ₂ K₀
 have hK:(K₀:Set G)=Set.univ:=TopologicalSpace.PositiveCompacts.coe_top
 rw [hK,measure_univ,one_smul] at h1 h2
 intro s _
 rw [h2,<-h1]
open MeasureTheory Filter Set Matrix
noncomputable instance instMeasurableSpaceMatrixC (n:ℕ):
 MeasurableSpace (Matrix (Fin n) (Fin n) ℂ):=borel _
instance instBorelSpaceMatrixC (n:ℕ):BorelSpace (Matrix (Fin n) (Fin n) ℂ):=⟨rfl⟩
abbrev UGroup (N:ℕ):=Matrix.unitaryGroup (Fin N) ℂ
lemma zQc3 {N:ℕ} (θ:Fin N->ℝ):
 Matrix.diagonal (fun j=>Complex.exp (θ j*Complex.I))∈Matrix.unitaryGroup (Fin N) ℂ:=by
 rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
  Matrix.diagonal_mul_diagonal,<-Matrix.diagonal_one]
 congr 1
 funext j
 simp only [Pi.star_apply,RCLike.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
  Complex.norm_exp_ofReal_mul_I]
 simp
noncomputable def zQd {N:ℕ} (θ:Fin N->ℝ):UGroup N:=
 ⟨Matrix.diagonal fun j=>Complex.exp (θ j*Complex.I),zQc3 θ⟩
lemma zQ4w (N:ℕ):Continuous (zQd (N:=N)):=by
 refine Continuous.subtype_mk ?_ _
 refine Continuous.matrix_diagonal ?_
 refine continuous_pi fun j=>?_
 exact Complex.continuous_exp.comp
  ((Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const)
open Classical in
noncomputable def retr {N:ℕ} (X:Matrix (Fin N) (Fin N) ℂ):UGroup N:=
 if h:X∈(Matrix.unitaryGroup (Fin N) ℂ:Set (Matrix (Fin N) (Fin N) ℂ)) then ⟨X,h⟩ else 1
lemma zQ30 {N:ℕ} {X:Matrix (Fin N) (Fin N) ℂ}
 (h:X∈Matrix.unitaryGroup (Fin N) ℂ):retr X=⟨X,h⟩:=by
 unfold retr
 rw [dif_pos (show X∈(Matrix.unitaryGroup (Fin N) ℂ:Set (Matrix (Fin N) (Fin N) ℂ)) from h)]
lemma zQ3f {N:ℕ} {X:Matrix (Fin N) (Fin N) ℂ}
 (h:X∉Matrix.unitaryGroup (Fin N) ℂ):retr X=1:=by
 unfold retr
 rw [dif_neg (show X∉(Matrix.unitaryGroup (Fin N) ℂ:Set (Matrix (Fin N) (Fin N) ℂ)) from h)]
lemma zQah (N:ℕ):Measurable (retr (N:=N)):=by
  have hS:MeasurableSet (Matrix.unitaryGroup (Fin N) ℂ:Set (Matrix (Fin N) (Fin N) ℂ)):=
    (zQ2z N).isClosed.measurableSet
  classical
  have key:=Measurable.dite (s:=(Matrix.unitaryGroup (Fin N) ℂ:Set (Matrix (Fin N) (Fin N) ℂ)))
    (f:=fun x=>(⟨x.1,x.2⟩:UGroup N)) (g:=fun _=>(1:UGroup N))
    (continuous_subtype_val.subtype_mk _).measurable measurable_const hS
  convert key using 1
  funext X
  by_cases h:X∈Matrix.unitaryGroup (Fin N) ℂ
  · rw [zQ30 h,
      dif_pos (show X∈(Matrix.unitaryGroup (Fin N) ℂ:Set (Matrix (Fin N) (Fin N) ℂ)) from h)]
  · rw [zQ3f h,
      dif_neg (show X∉(Matrix.unitaryGroup (Fin N) ℂ:Set (Matrix (Fin N) (Fin N) ℂ)) from h)]
lemma zQ5x (N:ℕ):Measurable (fun M:Matrix (Fin N) (Fin N) ℂ=>M⁻¹):=by
 have h:(fun M:Matrix (Fin N) (Fin N) ℂ=>M⁻¹)=fun M=>(M.det)⁻¹•M.adjugate:=by
  funext M;rw [Matrix.inv_def,Ring.inverse_eq_inv']
 rw [h]
 exact (zQh.measurable.inv).smul (continuous_id.matrix_adjugate).measurable
lemma zQ68 (N:ℕ):
 Measurable (fun M:Matrix (Fin N) (Fin N) ℂ=>zQ6 M):=by
 unfold zQ6
 exact (continuous_const.add (continuous_id.const_smul Complex.I)).measurable.mul
  ((zQ5x N).comp
      (continuous_const.sub (continuous_id.const_smul Complex.I)).measurable)
noncomputable def dens {N:ℕ} (M:Matrix (Fin N) (Fin N) ℂ):ℝ:=
 (((1+M^2).det).re)⁻¹^N
lemma zQai (N:ℕ):Measurable (dens (N:=N)):=by
 unfold dens
 exact ((Complex.continuous_re.comp (zQh.comp
  (continuous_const.add (continuous_pow 2)))).measurable.inv).pow_const N
noncomputable def psi {N:ℕ} (f:UGroup N->ENNReal) (M:Matrix (Fin N) (Fin N) ℂ):ENNReal:=
 f (retr (zQ6 M))*ENNReal.ofReal (dens M)
lemma zQbc {N:ℕ} {f:UGroup N->ENNReal} (hf:Measurable f):Measurable (psi f):=
 (hf.comp ((zQah N).comp (zQ68 N))).mul
  (ENNReal.measurable_ofReal.comp (zQai N))
section Conj
variable {N:ℕ}
lemma zQhk {U A:Matrix (Fin N) (Fin N) ℂ} (h1:U*star U=1) (h2:star U*U=1):
 (U*A*star U)⁻¹=U*A⁻¹*star U:=by
 rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_left_inv h1,
  Matrix.inv_eq_left_inv h2,Matrix.mul_assoc]
lemma zQbd {U M:Matrix (Fin N) (Fin N) ℂ} (h1:U*star U=1)
    (h2:star U*U=1):zQ6 (U*M*star U)=U*zQ6 M*star U:=by
  have e1:(1:Matrix (Fin N) (Fin N) ℂ)+Complex.I•(U*M*star U)=
      U*(1+Complex.I•M)*star U:=by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,h1,Matrix.mul_smul,Matrix.smul_mul]
  have e2:(1:Matrix (Fin N) (Fin N) ℂ)-Complex.I•(U*M*star U)=
      U*(1-Complex.I•M)*star U:=by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,h1,Matrix.mul_smul,Matrix.smul_mul]
  unfold zQ6
  rw [e1,e2,zQhk h1 h2]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (star U) U,h2,Matrix.one_mul]
lemma zQhl {U M:Matrix (Fin N) (Fin N) ℂ} (h1:U*star U=1) (h2:star U*U=1):
 dens (U*M*star U)=dens M:=by
 unfold dens
 have e:(1:Matrix (Fin N) (Fin N) ℂ)+(U*M*star U)^2=U*(1+M^2)*star U:=by
  rw [sq,sq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,h1]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (star U) U,h2,Matrix.one_mul]
 rw [e,Matrix.det_mul,Matrix.det_mul,mul_comm (U.det),mul_assoc,<-Matrix.det_mul,h1,
  Matrix.det_one,mul_one]
lemma zQhm {U:Matrix (Fin N) (Fin N) ℂ} (hU:U∈Matrix.unitaryGroup (Fin N) ℂ)
 (X:Matrix (Fin N) (Fin N) ℂ):
 retr (U*X*star U)=(⟨U,hU⟩:UGroup N)*retr X*(⟨U,hU⟩:UGroup N)⁻¹:=by
 have h1:U*star U=1:=Matrix.mem_unitaryGroup_iff.mp hU
 have h2:star U*U=1:=Matrix.mem_unitaryGroup_iff'.mp hU
 have hsU:star U∈Matrix.unitaryGroup (Fin N) ℂ:=
  Matrix.mem_unitaryGroup_iff.mpr (by rw [star_star];exact h2)
 by_cases hX:X∈Matrix.unitaryGroup (Fin N) ℂ
 · have hUX:U*X*star U∈Matrix.unitaryGroup (Fin N) ℂ:=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hX) hsU
   rw [zQ30 hUX,zQ30 hX]
   rfl
 · have hUX:U*X*star U∉Matrix.unitaryGroup (Fin N) ℂ:=by
      intro h
      apply hX
      have hXe:star U*(U*X*star U)*U=X:=by
       simp only [←Matrix.mul_assoc,h2,Matrix.one_mul]
       rw [Matrix.mul_assoc,h2,Matrix.mul_one]
      rw [←hXe]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hsU h) hU
   rw [zQ3f hUX,zQ3f hX,mul_one,mul_inv_cancel]
lemma zQik {f:UGroup N->ENNReal} (hf:∀ g V:UGroup N,f (g*V*g⁻¹)=f V)
 {U:Matrix (Fin N) (Fin N) ℂ} (hU:U∈Matrix.unitaryGroup (Fin N) ℂ)
 (M:Matrix (Fin N) (Fin N) ℂ):psi f (U*M*star U)=psi f M:=by
 have h1:U*star U=1:=Matrix.mem_unitaryGroup_iff.mp hU
 have h2:star U*U=1:=Matrix.mem_unitaryGroup_iff'.mp hU
 unfold psi
 rw [zQbd h1 h2,zQhm hU,hf,zQhl h1 h2]
lemma zQfu (f:UGroup N->ENNReal) (A:zQ1 N):
 psi f (zQ0 A)=f (zQb A)*ENNReal.ofReal (zQc A):=by
 unfold psi
 rw [zQ30 (zQ39 (zQ3 A))]
 rfl
end Conj
lemma zQ1h (x:ℝ):(1-Complex.I*(x:ℂ))≠0:=by
 intro h
 have:=congr_arg Complex.re h
 simp at this
lemma zQ5y (x:ℝ):
    Complex.exp (((2*Real.arctan x:ℝ):ℂ)*Complex.I)=
      (1+Complex.I*x)*(1-Complex.I*x)⁻¹:=by
  rw [eq_mul_inv_iff_mul_eq₀ (zQ1h x)]
  have hc2:Real.cos (Real.arctan x)^2*(1+x^2)=1:=by
    rw [Real.cos_sq_arctan];field_simp
  have hs:Real.sin (Real.arctan x)=x*Real.cos (Real.arctan x):=by
    rw [Real.sin_arctan,Real.cos_arctan];ring
  have hc2C:((Real.cos (Real.arctan x):ℝ):ℂ)^2*(1+(x:ℂ)^2)=1:=by
    exact_mod_cast hc2
  have hsC:((Real.sin (Real.arctan x):ℝ):ℂ)=(x:ℂ)*(Real.cos (Real.arctan x):ℂ):=by
    exact_mod_cast hs
  have hI:Complex.I^2=-1:=Complex.I_sq
  have hexp:Complex.exp (((2*Real.arctan x:ℝ):ℂ)*Complex.I)=
      Complex.exp (((Real.arctan x:ℝ):ℂ)*Complex.I)*
        Complex.exp (((Real.arctan x:ℝ):ℂ)*Complex.I):=by
    rw [←Complex.exp_add];congr 1;push_cast;ring
  rw [hexp,Complex.exp_mul_I,<-Complex.ofReal_cos,<-Complex.ofReal_sin,hsC]
  linear_combination (1+(x:ℂ)*Complex.I)*hc2C-
    ((Real.cos (Real.arctan x):ℝ):ℂ)^2*(x:ℂ)^2*(1+(x:ℂ)*Complex.I)*hI
lemma zQ79 {N:ℕ} (lam:Fin N->ℝ):
    zQ6 (Matrix.diagonal fun i=>(lam i:ℂ))=
      Matrix.diagonal fun i=>Complex.exp (((2*Real.arctan (lam i):ℝ):ℂ)*Complex.I):=by
  have e1:(1:Matrix (Fin N) (Fin N) ℂ)+Complex.I•Matrix.diagonal (fun i=>(lam i:ℂ))=
      Matrix.diagonal fun i=>1+Complex.I*lam i:=by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have e2:(1:Matrix (Fin N) (Fin N) ℂ)-Complex.I•Matrix.diagonal (fun i=>(lam i:ℂ))=
      Matrix.diagonal fun i=>1-Complex.I*lam i:=by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have e3:(Matrix.diagonal fun i=>1-Complex.I*(lam i:ℂ))⁻¹=
      Matrix.diagonal fun i=>(1-Complex.I*lam i)⁻¹:=by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal,<-Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (zQ1h (lam i))
  unfold zQ6
  rw [e1,e2,e3,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [zQ5y]
lemma zQcg {N:ℕ} (lam:Fin N->ℝ):
    dens (Matrix.diagonal fun i=>(lam i:ℂ))=((∏ i,(1+lam i^2))⁻¹)^N:=by
  unfold dens
  have e:(1:Matrix (Fin N) (Fin N) ℂ)+(Matrix.diagonal fun i=>(lam i:ℂ))^2=
      Matrix.diagonal fun i=>(((1+lam i^2:ℝ)):ℂ):=by
    rw [sq,Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp only [Matrix.add_apply,Matrix.one_apply_eq,Matrix.diagonal_apply_eq]
      push_cast;ring
    · simp [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  rw [e,Matrix.det_diagonal,<-Complex.ofReal_prod,Complex.ofReal_re]
lemma zQde {N:ℕ} (f:UGroup N->ENNReal) (lam:Fin N->ℝ):
    psi f (Matrix.diagonal fun i=>(lam i:ℂ))=
      f (zQd fun i=>2*Real.arctan (lam i))*
        ENNReal.ofReal (((∏ i,(1+lam i^2))⁻¹)^N):=by
  unfold psi
  rw [zQcg,zQ79,
    zQ30 (X:=Matrix.diagonal fun i=>
      Complex.exp (((2*Real.arctan (lam i):ℝ):ℂ)*Complex.I))
      (zQc3 fun i=>2*Real.arctan (lam i))]
  rfl
noncomputable def Tmap {N:ℕ} (lam:Fin N->ℝ):Fin N->ℝ:=fun i=>2*Real.arctan (lam i)
noncomputable def Tder {N:ℕ} (lam:Fin N->ℝ):(Fin N->ℝ)→L[ℝ] (Fin N->ℝ):=
 LinearMap.toContinuousLinearMap
  (Matrix.toLin' (Matrix.diagonal fun i=>2*(1+lam i^2)⁻¹))
lemma zQfv {N:ℕ} (lam v:Fin N->ℝ) (i:Fin N):
 Tder lam v i=2*(1+lam i^2)⁻¹*v i:=by
 simp [Tder,Matrix.toLin'_apply,Matrix.mulVec_diagonal]
lemma zQil {N:ℕ} (lam:Fin N->ℝ):(Tder lam).det=∏ i,2*(1+lam i^2)⁻¹:=by
 simp [ContinuousLinearMap.det,Tder,LinearMap.det_toLin',Matrix.det_diagonal]
lemma zQ9h {N:ℕ} (lam:Fin N->ℝ):HasFDerivAt Tmap (Tder lam) lam:=by
  rw [hasFDerivAt_pi']
  intro i
  have h1:HasFDerivAt (fun x:Fin N->ℝ=>x i) (ContinuousLinearMap.proj i) lam:=
    hasFDerivAt_apply (𝕜:=ℝ) i lam
  have h2:=((Real.hasDerivAt_arctan (lam i)).comp_hasFDerivAt lam h1).const_mul (2:ℝ)
  have h3:(ContinuousLinearMap.proj i:(Fin N->ℝ)→L[ℝ] ℝ).comp (Tder lam)=
      (2:ℝ)•((1/(1+lam i^2))•(ContinuousLinearMap.proj i:(Fin N->ℝ)→L[ℝ] ℝ)):=by
    ext v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,zQfv,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [h3]
  exact h2
lemma zQfw {N:ℕ}:
 Tmap '' (univ:Set (Fin N->ℝ))=univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi):=by
 ext θ
 simp only [mem_image,mem_univ,true_and,mem_univ_pi,mem_Ioo]
 constructor
 · rintro ⟨lam,rfl⟩ i
   have h1:=Real.neg_pi_div_two_lt_arctan (lam i)
   have h2:=Real.arctan_lt_pi_div_two (lam i)
   simp only [Tmap]
   constructor<;>linarith
 · intro h
   refine ⟨fun i=>Real.tan (θ i/2),?_⟩
   funext i
   have:=h i
   simp only [Tmap]
   rw [Real.arctan_tan (by linarith [this.1]) (by linarith [this.2])]
   ring
lemma zQbf {N:ℕ}:Function.Injective (Tmap (N:=N)):=by
 intro a b h
 funext i
 have:=congr_fun h i
 simp only [Tmap] at this
 exact Real.arctan_injective (by linarith)
lemma zQ9i {N:ℕ} (F:(Fin N->ℝ)->ENNReal):
    ∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),F θ=
      ∫⁻ lam,ENNReal.ofReal (∏ i,2*(1+lam i^2)⁻¹)*F (Tmap lam):=by
  rw [←zQfw,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    (fun x _=>(zQ9h x).hasFDerivWithinAt) (fun _ _ _ _ h=>zQbf h) F,
    Measure.restrict_univ]
  refine lintegral_congr fun lam=>?_
  rw [zQil,abs_of_pos (Finset.prod_pos fun i _=>by positivity)]
noncomputable def Vf {N:ℕ} (θ:Fin N->ℝ):ℝ:=
 ∏ i:Fin N,∏ j∈Finset.Ioi i,
   Complex.normSq (Complex.exp (θ i*Complex.I)-Complex.exp (θ j*Complex.I))
lemma zQ7a {N:ℕ} (θ:Fin N->ℝ):0<=Vf θ:=
 Finset.prod_nonneg fun _ _=>Finset.prod_nonneg fun _ _=>Complex.normSq_nonneg _
lemma zQ49 (N:ℕ):Continuous (Vf (N:=N)):=by
 unfold Vf
 refine continuous_finsetProd _ fun i _=>continuous_finsetProd _ fun j _=>?_
 exact Complex.continuous_normSq.comp
  ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply i)).mul
      continuous_const)).sub
  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply j)).mul
      continuous_const)))
lemma zQ8l (a b:ℝ):
    Complex.normSq ((1+Complex.I*a)*(1-Complex.I*a)⁻¹-
        (1+Complex.I*b)*(1-Complex.I*b)⁻¹)=
      4*(b-a)^2*((1+a^2)⁻¹*(1+b^2)⁻¹):=by
  set p:=(1-Complex.I*a)⁻¹ with zQjy
  set q:=(1-Complex.I*b)⁻¹ with zQnj
  have hp:(1-Complex.I*a)*p=1:=mul_inv_cancel₀ (zQ1h a)
  have hq:(1-Complex.I*b)*q=1:=mul_inv_cancel₀ (zQ1h b)
  have e:(1+Complex.I*a)*p-(1+Complex.I*b)*q=
      (2*Complex.I*((a:ℂ)-b))*(p*q):=by
    linear_combination (-(1+Complex.I*a)*p)*hq+((1+Complex.I*b)*q)*hp
  have hn:∀ x:ℝ,Complex.normSq (1-Complex.I*x)=1+x^2:=by
    intro x;simp [Complex.normSq_apply];ring
  have h2:Complex.normSq (2*Complex.I*((a:ℂ)-b))=4*(b-a)^2:=by
    simp [Complex.normSq_apply]<;>ring
  rw [e,Complex.normSq_mul (2*Complex.I*((a:ℂ)-b)) (p*q),Complex.normSq_mul p q,h2,
    zQjy,zQnj,Complex.normSq_inv,Complex.normSq_inv,hn,hn]
lemma zQfx {N:ℕ} (w:Fin N->ℝ):
 ∏ i,∏ j∈Finset.Ioi i,(w i*w j)=∏ i,w i^(N-1):=by
 simp only [Finset.prod_mul_distrib,Finset.prod_const,Fin.card_Ioi]
 rw [Finset.prod_comm' (t':=Finset.univ) (s':=fun j=>Finset.Iio j)
  (by intro i j;simp [Finset.mem_Ioi,Finset.mem_Iio])]
 simp only [Finset.prod_const,Fin.card_Iio]
 rw [←Finset.prod_mul_distrib]
 refine Finset.prod_congr rfl fun i _=>?_
 rw [←pow_add]
 congr 1
 have:=i.isLt
 omega
lemma zQfy {N:ℕ} (a b c:Fin N->Fin N->ℝ):
    ∏ i,∏ j∈Finset.Ioi i,(a i j*b i j*c i j)=
      (∏ i,∏ j∈Finset.Ioi i,a i j)*(∏ i,∏ j∈Finset.Ioi i,b i j)*
        ∏ i,∏ j∈Finset.Ioi i,c i j:=by
  simp only [Finset.prod_mul_distrib]
noncomputable def kap (N:ℕ):ℝ:=2^N*∏ i:Fin N,∏ _j∈Finset.Ioi i,(4:ℝ)
lemma zQfk (N:ℕ):0<kap N:=by
 unfold kap
 exact mul_pos (by positivity) (Finset.prod_pos fun _ _=>Finset.prod_pos fun _ _=>by norm_num)
lemma zQdf {N:ℕ} (lam:Fin N->ℝ):
    (∏ i,2*(1+lam i^2)⁻¹)*Vf (Tmap lam)=
      kap N*((((∏ i,(1+lam i^2))⁻¹)^N)*
        (∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i))^2):=by
  have hexp:∀ i,Complex.exp (((Tmap lam i:ℝ):ℂ)*Complex.I)=
      (1+Complex.I*lam i)*(1-Complex.I*lam i)⁻¹:=fun i=>zQ5y (lam i)
  unfold Vf
  simp only [hexp,zQ8l]
  have h1:=zQfy (N:=N) (fun _ _=>(4:ℝ)) (fun i j=>(lam j-lam i)^2)
    (fun i j=>(1+lam i^2)⁻¹*(1+lam j^2)⁻¹)
  have h4:=zQfx (N:=N) (fun i=>(1+lam i^2)⁻¹)
  have h5:∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i)^2=
      (∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i))^2:=by
    simp only [Finset.prod_pow]
  try simp only at h1 h4
  rw [h1,h4,h5]
  have h2:∏ i,2*(1+lam i^2)⁻¹=2^N*∏ i,(1+lam i^2)⁻¹:=by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have h3:(∏ i,(1+lam i^2)⁻¹)*∏ i,((1+lam i^2)⁻¹)^(N-1)=
      ((∏ i,(1+lam i^2))⁻¹)^N:=by
    rw [←Finset.prod_inv_distrib,<-Finset.prod_pow,<-Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _=>?_
    rw [←pow_succ']
    congr 1
    have:=i.isLt
    omega
  rw [h2,<-h3,kap]
  ring
lemma zQ6t {N:ℕ} (f:UGroup N->ENNReal):
    ∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),
        f (zQd θ)*ENNReal.ofReal (Vf θ)=
      ENNReal.ofReal (kap N)*∫⁻ lam:Fin N->ℝ,psi f (Matrix.diagonal fun i=>(lam i:ℂ))*
        ENNReal.ofReal ((∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i))^2):=by
  rw [zQ9i,<-lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun lam=>?_
  rw [zQde]
  have hP:0<=∏ i,2*(1+lam i^2)⁻¹:=Finset.prod_nonneg fun i _=>by positivity
  have hD:0<=((∏ i,(1+lam i^2))⁻¹)^N:=by positivity
  have hT:zQd (Tmap lam)=zQd fun i=>2*Real.arctan (lam i):=rfl
  rw [hT]
  calc ENNReal.ofReal (∏ i,2*(1+lam i^2)⁻¹)*
        (f (zQd fun i=>2*Real.arctan (lam i))*ENNReal.ofReal (Vf (Tmap lam)))
      = f (zQd fun i=>2*Real.arctan (lam i))*
          ENNReal.ofReal ((∏ i,2*(1+lam i^2)⁻¹)*Vf (Tmap lam)):=by
        rw [ENNReal.ofReal_mul hP];ring
    _ = f (zQd fun i=>2*Real.arctan (lam i))*
          ENNReal.ofReal (kap N*((((∏ i,(1+lam i^2))⁻¹)^N)*
            (∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i))^2)):=by
        rw [zQdf]
    _ = _:=by
        rw [ENNReal.ofReal_mul (zQfk N).le,ENNReal.ofReal_mul hD];ring
lemma zQke {N:ℕ} (μ:Measure (UGroup N)) [IsProbabilityMeasure μ]
 (zQ8:μ.IsMulLeftInvariant):μ=zQ1v N:=by
 haveI:=zQf N
 haveI:SecondCountableTopology (Matrix.unitaryGroup (Fin N) ℂ):=
  TopologicalSpace.Subtype.secondCountableTopology _
 haveI:=zQ3c N
 haveI:=zQ3o N
 haveI:=zQ8
 ext s hs
 exact zQ34 rfl (zQ1v N) μ s hs
lemma zQ69 {N:ℕ} {f:UGroup N->ENNReal} (hf:Measurable f):
    ∫⁻ U,f U ∂(zQ1v N)=(zQ7 N univ)⁻¹*
      ∫⁻ A,f (zQb A)*ENNReal.ofReal (zQc A):=by
  have hc:Measurable (zQb (n:=N)):=(zQv N).measurable
  have hρ:Measurable (fun H:zQ1 N=>ENNReal.ofReal (zQc H)):=
    ENNReal.measurable_ofReal.comp (zQ2x N).measurable
  unfold zQ1v
  rw [lintegral_smul_measure,smul_eq_mul]
  congr 1
  unfold zQ7
  have hm:Measurable (fun A:zQ1 N=>f (zQb A)):=hf.comp hc
  rw [lintegral_map hf hc,lintegral_withDensity_eq_lintegral_mul _ hρ hm]
  refine lintegral_congr fun A=>?_
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [mul_comm]
lemma zQaj {N:ℕ}
    (hW : ∃ c:ENNReal,c≠0∧c≠⊤∧∀ ψ:Matrix (Fin N) (Fin N) ℂ->ENNReal,Measurable ψ->
      (∀ U∈Matrix.unitaryGroup (Fin N) ℂ,∀ M,ψ (U*M*star U)=ψ M)->
      ∫⁻ A:Fin N->Fin N->ℝ,ψ (zQ0 A)=c*∫⁻ lam:Fin N->ℝ,
        ψ (Matrix.diagonal fun i=>(lam i:ℂ))*
          ENNReal.ofReal ((∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i))^2))
    (μ:Measure (UGroup N)) [IsProbabilityMeasure μ] (zQ8:μ.IsMulLeftInvariant):
    ∃ K :ENNReal,∀ f:UGroup N->ENNReal,Measurable f->
      (∀ g V:UGroup N,f (g*V*g⁻¹)=f V)->
      ∫⁻ U,f U ∂μ=K*∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),
        f (zQd θ)*ENNReal.ofReal (Vf θ):=by
  obtain ⟨c,-,-,hc⟩:=hW
  have hk0:ENNReal.ofReal (kap N)≠0:=by
    rw [Ne,ENNReal.ofReal_eq_zero,not_le];exact zQfk N
  refine ⟨(zQ7 N univ)⁻¹*c*(ENNReal.ofReal (kap N))⁻¹,fun f hf hcl=>?_⟩
  rw [zQke μ zQ8,zQ69 hf]
  have h1:∫⁻ A:zQ1 N,f (zQb A)*ENNReal.ofReal (zQc A)=
      ∫⁻ A:Fin N->Fin N->ℝ,psi f (zQ0 A):=
    lintegral_congr fun A=>(zQfu f A).symm
  have ha:(ENNReal.ofReal (kap N))⁻¹*ENNReal.ofReal (kap N)=1:=
    ENNReal.inv_mul_cancel hk0 ENNReal.ofReal_ne_top
  rw [h1,hc (psi f) (zQbc hf) (fun U hU M=>zQik hcl hU M),zQ6t,
    mul_assoc _ (ENNReal.ofReal (kap N))⁻¹,<-mul_assoc (ENNReal.ofReal (kap N))⁻¹,ha,one_mul,
    mul_assoc]
lemma zQjw {N:ℕ} (θ:Fin N->ℝ):
    ((Vf θ:ℝ):ℂ)=(Matrix.vandermonde (fun k=>Complex.exp (θ k*Complex.I))).det*
      (starRingEnd ℂ) (Matrix.vandermonde (fun k=>Complex.exp (θ k*Complex.I))).det:=by
  rw [Complex.mul_conj,Matrix.det_vandermonde]
  congr 1
  unfold Vf
  rw [map_prod Complex.normSq]
  refine Finset.prod_congr rfl fun i _=>?_
  rw [map_prod Complex.normSq]
  refine Finset.prod_congr rfl fun j _=>?_
  rw [←Complex.normSq_neg,neg_sub]
lemma zQ5z {N:ℕ} (v:Fin N->ℂ):
 (Matrix.vandermonde v).det=
      ∑ σ:Equiv.Perm (Fin N),((Equiv.Perm.sign σ:ℤ):ℂ)*∏ i,v i^(σ i:ℕ):=by
 rw [←Matrix.det_transpose,Matrix.det_apply']
 rfl
lemma zQfz (a b:ℕ):
    ∫ t in Ioo (-Real.pi) Real.pi,Complex.exp (t*Complex.I)^a*
        (starRingEnd ℂ) (Complex.exp (t*Complex.I))^b=
      if a=b then (2*Real.pi:ℂ) else 0:=by
  have hg:∀ t:ℝ,Complex.exp (t*Complex.I)^a*
      (starRingEnd ℂ) (Complex.exp (t*Complex.I))^b=
        Complex.exp ((((a:ℂ)-b)*Complex.I)*t):=by
    intro t
    rw [←Complex.exp_conj,<-Complex.exp_nat_mul,<-Complex.exp_nat_mul,<-Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  simp_rw [hg]
  rw [←integral_Ioc_eq_integral_Ioo,
     <-intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hab
  · subst hab
    simp only [sub_self,zero_mul,Complex.exp_zero,intervalIntegral.integral_const]
    simp
    ring
  · have hc:((a:ℂ)-b)*Complex.I≠0:=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have:Complex.exp ((((a:ℂ)-b)*Complex.I)*(Real.pi:ℝ))=
        Complex.exp ((((a:ℂ)-b)*Complex.I)*((-Real.pi:ℝ):ℂ)):=by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨(a:ℤ)-b,by push_cast;ring⟩
    rw [this,sub_self,zero_div]
lemma zQdg (a b:ℕ):
    Integrable (fun t:ℝ=>Complex.exp (t*Complex.I)^a*
        (starRingEnd ℂ) (Complex.exp (t*Complex.I))^b)
      (volume.restrict (Ioo (-Real.pi) Real.pi)):=by
  have hc:Continuous (fun t:ℝ=>Complex.exp (t*Complex.I)^a*
      (starRingEnd ℂ) (Complex.exp (t*Complex.I))^b):=by
    have he:Continuous (fun t:ℝ=>Complex.exp (t*Complex.I)):=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact (he.pow a).mul ((Complex.continuous_conj.comp he).pow b)
  exact (hc.integrableOn_Icc (a:=-Real.pi) (b:=Real.pi)).mono_set Ioo_subset_Icc_self
lemma zQ6u (N:ℕ):
    ∫ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),((Vf θ:ℝ):ℂ)=
      (N.factorial:ℂ)*(2*Real.pi)^N:=by
  have hexp:∀ θ:Fin N->ℝ,((Vf θ:ℝ):ℂ)=∑ σ:Equiv.Perm (Fin N),∑ τ:Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ:ℤ):ℂ)*((Equiv.Perm.sign τ:ℤ):ℂ)*
        ∏ i,(Complex.exp (θ i*Complex.I)^(σ i:ℕ)*
          (starRingEnd ℂ) (Complex.exp (θ i*Complex.I))^(τ i:ℕ)):=by
    intro θ
    rw [zQjw,zQ5z,map_sum,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _=>Finset.sum_congr rfl fun τ _=>?_
    simp only [map_mul,map_prod,map_pow,map_intCast,Finset.prod_mul_distrib]
    ring
  have hbox:volume.restrict (univ.pi fun _:Fin N=>Ioo (-Real.pi) Real.pi)=
      Measure.pi (fun _:Fin N=>volume.restrict (Ioo (-Real.pi) Real.pi)):=by
    rw [MeasureTheory.volume_pi,Measure.restrict_pi_pi]
  have zQ1w:∀ σ τ:Equiv.Perm (Fin N),
      Integrable (fun θ:Fin N->ℝ=>∏ i,(Complex.exp (θ i*Complex.I)^(σ i:ℕ)*
          (starRingEnd ℂ) (Complex.exp (θ i*Complex.I))^(τ i:ℕ)))
        (Measure.pi (fun _:Fin N=>volume.restrict (Ioo (-Real.pi) Real.pi)))∧
      ∫ θ,∏ i,(Complex.exp (θ i*Complex.I)^(σ i:ℕ)*
          (starRingEnd ℂ) (Complex.exp (θ i*Complex.I))^(τ i:ℕ))
        ∂(Measure.pi (fun _:Fin N=>volume.restrict (Ioo (-Real.pi) Real.pi)))=
        if σ=τ then (2*Real.pi:ℂ)^N else 0:=by
    intro σ τ
    constructor
    · exact Integrable.fintype_prod (f:=fun i (t:ℝ)=>Complex.exp (t*Complex.I)^(σ i:ℕ)*
        (starRingEnd ℂ) (Complex.exp (t*Complex.I))^(τ i:ℕ)) fun i=>zQdg _ _
    · rw [integral_fintype_prod_eq_prod (𝕜:=ℂ) (fun i (t:ℝ)=>
        Complex.exp (t*Complex.I)^(σ i:ℕ)*
          (starRingEnd ℂ) (Complex.exp (t*Complex.I))^(τ i:ℕ))]
      simp only [zQfz,Fin.val_inj]
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ,forall_const,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin]
      by_cases h:σ=τ
      · simp [h]
      · have:¬∀ i,σ i=τ i:=fun h'=>h (Equiv.ext h')
        simp [h,this]
  simp_rw [hexp]
  rw [hbox,integral_finset_sum _ (fun σ _=>integrable_finset_sum _
    (fun τ _=>(zQ1w σ τ).1.const_mul _))]
  simp_rw [integral_finset_sum _ (fun τ _=>(zQ1w _ τ).1.const_mul _),integral_const_mul,
    (zQ1w _ _).2,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have hs:∀ σ:Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ:ℤ):ℂ)*((Equiv.Perm.sign σ:ℤ):ℂ)=1:=by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h<;>simp [h]
  simp only [hs,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul]
lemma zQ17 {N:ℕ} {E:Type*} [NormedAddCommGroup E] {F:(Fin N->ℝ)->E}
 (hF:Continuous F):
 IntegrableOn F (univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi)):=by
 refine (hF.continuousOn.integrableOn_compact
  (isCompact_univ_pi fun _=>isCompact_Icc (a:=-Real.pi) (b:=Real.pi))).mono_set ?_
 exact Set.pi_mono fun _ _=>Ioo_subset_Icc_self
lemma zQet (N:ℕ):
    ∫ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),Vf θ=
      (N.factorial:ℝ)*(2*Real.pi)^N:=by
  have h:=zQ6u N
  rw [integral_complex_ofReal] at h
  exact_mod_cast h
lemma zQdh (N:ℕ):
    ∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),ENNReal.ofReal (Vf θ)=
      ENNReal.ofReal ((N.factorial:ℝ)*(2*Real.pi)^N):=by
  rw [←zQet N,ofReal_integral_eq_lintegral_ofReal (zQ17 (zQ49 N))
    (Filter.Eventually.of_forall fun θ=>zQ7a θ)]
lemma zQ6m {N:ℕ}
    (hW : ∃ c:ENNReal,c≠0∧c≠⊤∧∀ ψ:Matrix (Fin N) (Fin N) ℂ->ENNReal,Measurable ψ->
      (∀ U∈Matrix.unitaryGroup (Fin N) ℂ,∀ M,ψ (U*M*star U)=ψ M)->
      ∫⁻ A:Fin N->Fin N->ℝ,ψ (zQ0 A)=c*∫⁻ lam:Fin N->ℝ,
        ψ (Matrix.diagonal fun i=>(lam i:ℂ))*
          ENNReal.ofReal ((∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i))^2))
    (μ:Measure (UGroup N)) [IsProbabilityMeasure μ] (zQ8:μ.IsMulLeftInvariant):
    ∀ f : UGroup N->ENNReal,Measurable f->(∀ g V:UGroup N,f (g*V*g⁻¹)=f V)->
      ∫⁻ U,f U ∂μ=(ENNReal.ofReal ((N.factorial:ℝ)*(2*Real.pi)^N))⁻¹*
        ∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),
          f (zQd θ)*ENNReal.ofReal (Vf θ):=by
  obtain ⟨K,hK⟩:=zQaj hW μ zQ8
  have h1:=hK (fun _=>1) measurable_const (fun _ _=>rfl)
  simp only [lintegral_const,measure_univ,one_mul] at h1
  rw [zQdh] at h1
  have hK':K=(ENNReal.ofReal ((N.factorial:ℝ)*(2*Real.pi)^N))⁻¹:=
    ENNReal.eq_inv_of_mul_eq_one_left h1.symm
  intro f hf hcl
  rw [hK f hf hcl,hK']
lemma zQ7b {N:ℕ} (μ:Measure (UGroup N)) [IsProbabilityMeasure μ]
    (hK : ∀ f:UGroup N->ENNReal,Measurable f->(∀ g V:UGroup N,f (g*V*g⁻¹)=f V)->
      ∫⁻ U,f U ∂μ=(ENNReal.ofReal ((N.factorial:ℝ)*(2*Real.pi)^N))⁻¹*
        ∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),
          f (zQd θ)*ENNReal.ofReal (Vf θ))
    (g:UGroup N->ℝ) (hg:Continuous g) (hcl:∀ a U:UGroup N,g (a*U*a⁻¹)=g U):
    ∫ U,g U ∂μ=((N.factorial:ℝ)*(2*Real.pi)^N)⁻¹*
      ∫ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),g (zQd θ)*Vf θ:=by
  haveI:=zQf N
  have hC:0<(N.factorial:ℝ)*(2*Real.pi)^N:=by
    have:=Real.pi_pos
    have:=Nat.factorial_pos N
    positivity
  have hint:Integrable g μ:=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have zQ8g:Integrable (fun θ=>g (zQd θ)*Vf θ)
      (volume.restrict (univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi))):=
    zQ17 ((hg.comp (zQ4w N)).mul (zQ49 N))
  have hp:=hK (fun U=>ENNReal.ofReal (g U)) (ENNReal.measurable_ofReal.comp hg.measurable)
    (fun a U=>by simp only [hcl])
  have hn:=hK (fun U=>ENNReal.ofReal (-g U))
    (ENNReal.measurable_ofReal.comp hg.measurable.neg) (fun a U=>by simp only [hcl])
  try simp only at hp hn
  have e1:∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),
      ENNReal.ofReal (g (zQd θ))*ENNReal.ofReal (Vf θ)=
      ∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),
        ENNReal.ofReal (g (zQd θ)*Vf θ):=
    lintegral_congr fun θ=>(ENNReal.ofReal_mul' (zQ7a θ)).symm
  have e2:∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),
      ENNReal.ofReal (-g (zQd θ))*ENNReal.ofReal (Vf θ)=
      ∫⁻ θ in univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi),
        ENNReal.ofReal (-(g (zQd θ)*Vf θ)):=
    lintegral_congr fun θ=>by rw [←ENNReal.ofReal_mul' (zQ7a θ),neg_mul]
  rw [e1] at hp
  rw [e2] at hn
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part zQ8g,hp,hn,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hC.le,
     <-mul_sub]
theorem zQdi (N:ℕ)
    (hW : ∃ c:ENNReal,c≠0∧c≠⊤∧∀ ψ:Matrix (Fin N) (Fin N) ℂ->ENNReal,Measurable ψ->
      (∀ U∈Matrix.unitaryGroup (Fin N) ℂ,∀ M,ψ (U*M*star U)=ψ M)->
      ∫⁻ A:Fin N->Fin N->ℝ,ψ (zQ0 A)=c*∫⁻ lam:Fin N->ℝ,
        ψ (Matrix.diagonal fun i=>(lam i:ℂ))*
          ENNReal.ofReal ((∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i))^2))
    (μ:MeasureTheory.Measure (UGroup N)) [MeasureTheory.IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) (Φ:UGroup N->ℂ) (hΦ:Continuous Φ)
    (hcl:∀ g U:UGroup N,Φ (g*U*g⁻¹)=Φ U):
    ∫ U,Φ U ∂μ=((N.factorial:ℂ)*(2*Real.pi)^N)⁻¹*
      ∫ θ in Set.univ.pi (fun _:Fin N=>Set.Ioo (-Real.pi) Real.pi),
        Φ (zQd θ)*∏ i:Fin N,∏ j∈Finset.Ioi i,
          ((Complex.normSq (Complex.exp (θ i*Complex.I)-Complex.exp (θ j*Complex.I)):ℝ):ℂ):=by
  have hK:=zQ6m hW μ zQ8
  have hre:=zQ7b μ hK (fun U=>(Φ U).re) (Complex.continuous_re.comp hΦ)
    (fun a U=>by simp only [hcl])
  have him:=zQ7b μ hK (fun U=>(Φ U).im) (Complex.continuous_im.comp hΦ)
    (fun a U=>by simp only [hcl])
  haveI:=zQf N
  have hint:Integrable Φ μ:=
    hΦ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Φ)
  have zQ8g:Integrable (fun θ=>Φ (zQd θ)*((Vf θ:ℝ):ℂ))
      (volume.restrict (univ.pi (fun _:Fin N=>Ioo (-Real.pi) Real.pi))):=
    zQ17 ((hΦ.comp (zQ4w N)).mul
      (Complex.continuous_ofReal.comp (zQ49 N)))
  have hV:∀ θ:Fin N->ℝ,(∏ i:Fin N,∏ j∈Finset.Ioi i,
      ((Complex.normSq (Complex.exp (θ i*Complex.I)-Complex.exp (θ j*Complex.I)):ℝ):ℂ))=
      ((Vf θ:ℝ):ℂ):=by
    intro θ
    simp only [Vf,Complex.ofReal_prod]
  simp_rw [hV]
  have hc:((N.factorial:ℂ)*(2*Real.pi)^N)⁻¹=
      ((((N.factorial:ℝ)*(2*Real.pi)^N)⁻¹:ℝ):ℂ):=by
    simp only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
  rw [hc]
  have hr1:=integral_re hint
  have hr2:=integral_re zQ8g
  have hi1:=integral_im hint
  have hi2:=integral_im zQ8g
  simp only [RCLike.re_to_complex,RCLike.im_to_complex,Complex.re_mul_ofReal,
    Complex.im_mul_ofReal] at hr1 hr2 hi1 hi2
  apply Complex.ext
  · rw [Complex.re_ofReal_mul,<-hr1,<-hr2]
    exact hre
  · rw [Complex.im_ofReal_mul,<-hi1,<-hi2]
    exact him
end CayleyHaar
end OMA.WeylU
end
section
namespace OMA.HaarProj
open MeasureTheory
open scoped Matrix
noncomputable section
variable {Ω ι:Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
def zQe (v:ι×ι->ℂ):Matrix ι ι ℂ:=Matrix.of fun i j=>v (i,j)
@[simp] lemma zQ2d (v:ι×ι->ℂ) (i j:ι):zQe v i j=v (i,j):=rfl
lemma zQ7c (v w:ι×ι->ℂ):zQe (v+w)=zQe v+zQe w:=by
 ext i j;simp
lemma zQ6a (c:ℂ) (v:ι×ι->ℂ):zQe (c•v)=c•zQe v:=by
 ext i j;simp
def commutant (G:Set (Matrix ι ι ℂ)):Submodule ℂ (ι×ι->ℂ) where
 carrier:={v | ∀ g∈G,g*zQe v=zQe v*g}
 add_mem':=by
    intro v w hv hw g hg
    simp only [Set.mem_setOf_eq] at hv hw ⊢
    rw [zQ7c,Matrix.mul_add,Matrix.add_mul,hv g hg,hw g hg]
 zero_mem':=by
    intro g _
    have:zQe (0:ι×ι->ℂ)=0:=by ext i j;simp
    simp [this]
 smul_mem':=by
    intro c v hv g hg
    simp only [Set.mem_setOf_eq] at hv ⊢
    rw [zQ6a,Matrix.mul_smul,Matrix.smul_mul,hv g hg]
lemma zQ4f {g:Matrix ι ι ℂ} (hg:gᴴ*g=1) (i j:ι): ‖g i j‖ <=1:=by
  have h:=congrFun (congrFun hg j) j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply_eq] at h
  have h2:(∑ k, ‖g k j‖ ^2:ℝ)=1:=by
    have:(∑ k,((‖g k j‖ ^2:ℝ):ℂ))=1:=by
      rw [←h]
      refine Finset.sum_congr rfl fun k _=>?_
      rw [Complex.ofReal_pow,<-Complex.conj_mul']
      rfl
    exact_mod_cast this
  have h3: ‖g i j‖ ^2<=1:=by
    rw [←h2]
    exact Finset.single_le_sum (f:=fun k=> ‖g k j‖ ^2) (fun k _=>by positivity)
      (Finset.mem_univ i)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3
structure HaarData (μ:Measure Ω) (M:Ω->Matrix ι ι ℂ) (G:Set (Matrix ι ι ℂ)):Prop where
 prob:IsProbabilityMeasure μ
 meas:∀ F:Matrix ι ι ℂ->ℂ,Continuous F->AEStronglyMeasurable (fun ω=>F (M ω)) μ
 mem:∀ᵐ ω ∂μ,M ω∈G
 unit:∀ g∈G,gᴴ*g=1∧g*gᴴ=1
 inv:∀ g∈G,∀ F:Matrix ι ι ℂ->ℂ,Continuous F->
  ∫ ω,F (g*M ω) ∂μ=∫ ω,F (M ω) ∂μ
variable {μ:Measure Ω} {M:Ω->Matrix ι ι ℂ} {G:Set (Matrix ι ι ℂ)}
lemma HaarData.bdd (h:HaarData μ M G):∀ᵐ ω ∂μ,∀ i j, ‖M ω i j‖ <=1:=by
 filter_upwards [h.mem] with ω hω i j
 exact zQ4f (h.unit _ hω).1 i j
lemma HaarData.zQ4x (h:HaarData μ M G) (i k j l:ι) (c:ℂ):
 Integrable (fun ω=>M ω i k*c*star (M ω j l)) μ:=by
 have:=h.prob
 refine Integrable.of_bound
  (((h.meas _ (continuous_apply_apply i k)).mul aestronglyMeasurable_const).mul
  (h.meas _ (continuous_apply_apply j l)).star) (‖c‖) ?_
 filter_upwards [h.bdd] with ω hω
 rw [norm_mul,norm_mul,norm_star]
 have h1:=hω i k
 have h2:=hω j l
 calc ‖M ω i k‖ * ‖c‖ * ‖M ω j l‖ <=1* ‖c‖ *1:=by gcongr
  _= ‖c‖ :=by ring
lemma zQ4n (A X:Matrix ι ι ℂ) (i j:ι):
 (A*X*Aᴴ) i j=∑ k,∑ l,A i k*X k l*star (A j l):=by
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
 rw [Finset.sum_comm]
lemma HaarData.zQ3g (h:HaarData μ M G) (X:Matrix ι ι ℂ) (i j:ι):
 Integrable (fun ω=>(M ω*X*(M ω)ᴴ) i j) μ:=by
 simp_rw [zQ4n]
 exact integrable_finset_sum _ fun k _=>integrable_finset_sum _ fun l _=>
  h.zQ4x i k j l (X k l)
def avg (h:HaarData μ M G):(ι×ι->ℂ)→ₗ[ℂ] (ι×ι->ℂ) where
 toFun v p:=∫ ω,(M ω*zQe v*(M ω)ᴴ) p.1 p.2 ∂μ
 map_add' v w:=by
    funext p
    simp only [Pi.add_apply,zQ7c,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
    exact integral_add (h.zQ3g _ _ _) (h.zQ3g _ _ _)
 map_smul' c v:=by
    funext p
    simp only [Pi.smul_apply,zQ6a,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
     smul_eq_mul,RingHom.id_apply]
    exact integral_const_mul c _
lemma zQ5c (h:HaarData μ M G) (v:ι×ι->ℂ) (p:ι×ι):
 avg h v p=∫ ω,(M ω*zQe v*(M ω)ᴴ) p.1 p.2 ∂μ:=rfl
lemma zQim (h:HaarData μ M G) (v:ι×ι->ℂ) {g:Matrix ι ι ℂ} (hg:g∈G):
    g*zQe (avg h v)*gᴴ=zQe (avg h v):=by
  ext i j
  rw [zQ4n,zQ2d,zQ5c]
  have hF:Continuous (fun A:Matrix ι ι ℂ=>(A*zQe v*Aᴴ) i j):=by
    simp_rw [zQ4n]
    refine continuous_finset_sum _ fun k _=>continuous_finset_sum _ fun l _=>?_
    exact ((continuous_apply_apply i k).mul continuous_const).mul
      (continuous_apply_apply j l).star
  rw [←h.inv g hg _ hF]
  have hexp:∀ ω,((g*M ω)*zQe v*(g*M ω)ᴴ) i j=
      ∑ k,∑ l,g i k*(M ω*zQe v*(M ω)ᴴ) k l*star (g j l):=by
    intro ω
    rw [Matrix.conjTranspose_mul,<-zQ4n]
    simp only [Matrix.mul_assoc]
  simp_rw [hexp]
  have hint:∀ k l,Integrable
      (fun ω=>g i k*(M ω*zQe v*(M ω)ᴴ) k l*star (g j l)) μ:=
    fun k l=>((h.zQ3g _ k l).const_mul _).mul_const _
  rw [integral_finset_sum _ fun k _=>integrable_finset_sum _ fun l _=>hint k l]
  refine Finset.sum_congr rfl fun k _=>?_
  rw [integral_finset_sum _ fun l _=>hint k l]
  refine Finset.sum_congr rfl fun l _=>?_
  simp only [zQ2d,zQ5c]
  rw [integral_mul_const,integral_const_mul]
lemma zQkf (h:HaarData μ M G) (v:ι×ι->ℂ):avg h v∈commutant G:=by
 intro g hg
 have h1:=zQim h v hg
 have hu:=(h.unit g hg).1
 calc g*zQe (avg h v)=g*zQe (avg h v)*(gᴴ*g):=by rw [hu,Matrix.mul_one]
  _=(g*zQe (avg h v)*gᴴ)*g:=by simp only [Matrix.mul_assoc]
  _=zQe (avg h v)*g:=by rw [h1]
lemma zQkg (h:HaarData μ M G) (v:ι×ι->ℂ) (hv:v∈commutant G):avg h v=v:=by
 have:=h.prob
 funext p
 rw [zQ5c]
 have hae:∀ᵐ ω ∂μ,(M ω*zQe v*(M ω)ᴴ) p.1 p.2=v p:=by
  filter_upwards [h.mem] with ω hω
  rw [hv _ hω,Matrix.mul_assoc,(h.unit _ hω).2,Matrix.mul_one,zQ2d]
 rw [integral_congr_ae hae]
 simp
end
end OMA.HaarProj
namespace OMA.HaarProj
open MeasureTheory
open scoped Matrix
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def zQi (ι:Type*) [Fintype ι] [DecidableEq ι]:Set (Matrix ι ι ℂ):=
 {g | gᴴ*g=1∧g*gᴴ=1}
def zQk (σ:Equiv.Perm ι):Matrix ι ι ℂ:=Matrix.of fun i j=>if i=σ j then 1 else 0
lemma zQ4g (σ:Equiv.Perm ι) (X:Matrix ι ι ℂ) (i j:ι):
 (zQk σ*X) i j=X (σ.symm i) j:=by
 simp only [Matrix.mul_apply,zQk,Matrix.of_apply,ite_mul,one_mul,zero_mul]
 rw [Finset.sum_eq_single (σ.symm i)]
 · simp
 · intro k _ hk
   have:i≠σ k:=fun h=>hk (by rw [h];simp)
   simp [this]
 · simp
lemma zQ4h (σ:Equiv.Perm ι) (X:Matrix ι ι ℂ) (i j:ι):
 (X*zQk σ) i j=X i (σ j):=by
 simp only [Matrix.mul_apply,zQk,Matrix.of_apply,mul_ite,mul_one,mul_zero]
 rw [Finset.sum_ite_eq']
 simp
lemma zQ3x (σ:Equiv.Perm ι):zQk σ∈zQi ι:=by
  constructor
  · ext j k
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,zQk,Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ j)]
    · simp [σ.injective.eq_iff]
    · intro i _ hi
      simp [hi]
    · simp
  · ext j k
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,zQk,Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm j)]
    · by_cases hjk:j=k
      · simp [hjk]
      · simp [hjk,Ne.symm hjk]
    · intro x _ hx
      have:j≠σ x:=fun h=>hx (by rw [h];simp)
      simp [this]
    · simp
end
end OMA.HaarProj
namespace OMA.HaarProj
open MeasureTheory
open scoped Matrix
noncomputable section
variable {Ω ι κ:Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {μ:Measure Ω} {M:Ω->Matrix ι ι ℂ} {G:Set (Matrix ι ι ℂ)}
lemma HaarData.map (h:HaarData μ M G) (Φ:Matrix ι ι ℂ→*Matrix κ κ ℂ) (hΦ:Continuous Φ)
 (hu:∀ g∈G,(Φ g)ᴴ*Φ g=1∧Φ g*(Φ g)ᴴ=1):
 HaarData μ (fun ω=>Φ (M ω)) (Φ '' G) where
 prob:=h.prob
 meas F hF:=h.meas (fun A=>F (Φ A)) (hF.comp hΦ)
 mem:=by
  filter_upwards [h.mem] with ω hω
  exact ⟨M ω,hω,rfl⟩
 unit:=by
  rintro _ ⟨g,hg,rfl⟩
  exact hu g hg
 inv:=by
  rintro _ ⟨g,hg,rfl⟩ F hF
  have:=h.inv g hg (fun A=>F (Φ A)) (hF.comp hΦ)
  simpa only [map_mul] using this
def zQm (k:ℕ) (A:Matrix ι ι ℂ):Matrix (Fin k->ι) (Fin k->ι) ℂ:=
 Matrix.of fun I J=>∏ a,A (I a) (J a)
lemma zQ9j (k:ℕ) (A B:Matrix ι ι ℂ):zQm k (A*B)=zQm k A*zQm k B:=by
 ext I J
 simp only [zQm,Matrix.of_apply,Matrix.mul_apply]
 rw [Finset.prod_univ_sum]
 simp only [Fintype.piFinset_univ,<-Finset.prod_mul_distrib]
lemma zQdj (k:ℕ):zQm k (1:Matrix ι ι ℂ)=1:=by
  ext I J
  simp only [zQm,Matrix.of_apply,Matrix.one_apply]
  by_cases hIJ:I=J
  · subst hIJ;simp
  · rw [if_neg hIJ]
    obtain ⟨a,ha⟩:∃ a,I a≠J a:=by
      by_contra hc
      exact hIJ (funext fun a=>not_not.mp fun h=>hc ⟨a,h⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
def zQ2e (k:ℕ):Matrix ι ι ℂ→*Matrix (Fin k->ι) (Fin k->ι) ℂ where
 toFun:=zQm k
 map_one':=zQdj k
 map_mul':=zQ9j k
lemma zQ7d (k:ℕ) (A:Matrix ι ι ℂ):zQm k Aᴴ=(zQm k A)ᴴ:=by
 ext I J
 simp [zQm,Matrix.conjTranspose_apply,star_prod]
lemma zQak (k:ℕ):Continuous (zQm (ι:=ι) k):=by
 refine continuous_pi fun I=>continuous_pi fun J=>?_
 simp only [zQm,Matrix.of_apply]
 exact continuous_finset_prod _ fun a _=>continuous_apply_apply (I a) (J a)
lemma zQdk (k:ℕ) {g:Matrix ι ι ℂ} (hg:gᴴ*g=1∧g*gᴴ=1):
 (zQm k g)ᴴ*zQm k g=1∧zQm k g*(zQm k g)ᴴ=1:=by
 rw [←zQ7d,<-zQ9j,<-zQ9j,hg.1,hg.2,zQdj]
 exact ⟨rfl,rfl⟩
end
end OMA.HaarProj
end
section
open scoped Matrix BigOperators
namespace OMA.HaarProj
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℕ}
def zQj (σ:Equiv.Perm (Fin p)):Matrix (Fin p->ι) (Fin p->ι) ℂ:=
 Matrix.of fun I J=>if I=J∘σ then 1 else 0
def zQ1s (σ:Equiv.Perm (Fin p)):(Fin p->ι)×(Fin p->ι)->ℂ:=
 fun q=>if q.1=q.2∘σ then 1 else 0
lemma zQ6n (σ:Equiv.Perm (Fin p)):zQe (zQ1s (ι:=ι) σ)=zQj σ:=by
 ext I J;rfl
lemma zQch (σ:Equiv.Perm (Fin p)) (I K:Fin p->ι):I=K∘σ↔K=I∘σ.symm:=by
 constructor
 · rintro rfl;funext s;simp
 · rintro rfl;funext s;simp
lemma zQ5d (A:Matrix ι ι ℂ) (σ:Equiv.Perm (Fin p)):
 zQm p A*zQj σ=zQj σ*zQm p A:=by
 ext I J
 simp only [Matrix.mul_apply,zQm,zQj,Matrix.of_apply,mul_ite,mul_one,mul_zero,ite_mul,
  one_mul,zero_mul]
 simp_rw [zQch σ I]
 rw [Finset.sum_ite_eq',Finset.sum_ite_eq']
 simp only [Finset.mem_univ,if_true,Function.comp_apply]
 exact Fintype.prod_equiv σ _ _ (fun s=>by simp)
lemma zQ5s (σ:Equiv.Perm (Fin p)):
 zQ1s σ∈commutant (zQ2e p '' zQi ι):=by
 rintro _ ⟨W,_,rfl⟩
 rw [zQ6n]
 exact zQ5d W σ
def drho (p:ℕ) (G:Matrix ι ι ℂ):Matrix (Fin p->ι) (Fin p->ι) ℂ:=
 Matrix.of fun I J=>∑ s,(∏ t∈Finset.univ.erase s,(1:Matrix ι ι ℂ) (I t) (J t))*G (I s) (J s)
def zQ1b (G Q:Matrix ι ι ℂ) (θ:ℝ):Matrix ι ι ℂ:=
 1+(Real.sin θ:ℂ)•G+((Real.cos θ:ℂ)-1)•Q
lemma zQ5t (G Q:Matrix ι ι ℂ) (x y:ι):
    HasDerivAt (fun θ:ℝ=>zQ1b G Q θ x y) (G x y) 0:=by
  have h1:HasDerivAt (fun θ:ℝ=>(Real.sin θ:ℂ)) 1 0:=by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have h2:HasDerivAt (fun θ:ℝ=>(Real.cos θ:ℂ)-1) 0 0:=by
    simpa using ((Real.hasDerivAt_cos 0).ofReal_comp).sub_const 1
  have e:(fun θ:ℝ=>zQ1b G Q θ x y)=fun θ:ℝ=>(1:Matrix ι ι ℂ) x y+
      ((Real.sin θ:ℂ)*G x y+((Real.cos θ:ℂ)-1)*Q x y):=by
    funext θ
    simp only [zQ1b,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [e]
  have:=((h1.mul_const (G x y)).add (h2.mul_const (Q x y))).const_add ((1:Matrix ι ι ℂ) x y)
  simpa using this
lemma zQg0 (G Q:Matrix ι ι ℂ):zQ1b G Q 0=1:=by
 simp [zQ1b]
lemma zQ3a (G Q:Matrix ι ι ℂ) (I J:Fin p->ι):
 HasDerivAt (fun θ:ℝ=>zQm p (zQ1b G Q θ) I J) (drho p G I J) 0:=by
 have h:=HasDerivAt.fun_finsetProd (u:=Finset.univ)
  (f:=fun s θ=>zQ1b G Q θ (I s) (J s)) (f':=fun s=>G (I s) (J s))
  (fun s _=>zQ5t G Q (I s) (J s))
 simp only [zQg0,smul_eq_mul] at h
 exact h
lemma zQ7e {X:Matrix (Fin p->ι) (Fin p->ι) ℂ}
    (hX:∀ W∈zQi ι,zQm p W*X=X*zQm p W)
    (G Q:Matrix ι ι ℂ) (hW:∀ θ:ℝ,zQ1b G Q θ∈zQi ι):
    drho p G*X=X*drho p G:=by
  ext I J
  have d1:HasDerivAt (fun θ=>(zQm p (zQ1b G Q θ)*X) I J) ((drho p G*X) I J) 0:=by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun K _=>(zQ3a G Q I K).mul_const (X K J)
  have d2:HasDerivAt (fun θ=>(X*zQm p (zQ1b G Q θ)) I J) ((X*drho p G) I J) 0:=by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun K _=>(zQ3a G Q K J).const_mul (X I K)
  have d4:HasDerivAt (fun _:ℝ=>(0:ℂ)) ((drho p G*X) I J-(X*drho p G) I J) 0:=
    (d1.sub d2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ=>
      (by rw [hX _ (hW θ),sub_self]:
        (zQm p (zQ1b G Q θ)*X) I J-(X*zQm p (zQ1b G Q θ)) I J=0).symm)
  exact sub_eq_zero.mp (d4.unique (hasDerivAt_const 0 0))
lemma zQ7f (G Q:Matrix ι ι ℂ) (hG:Gᴴ=-G) (hQ:Qᴴ=Q) (hQQ:Q*Q=Q)
    (hGQ:G*Q=G) (hQG:Q*G=G) (hGG:G*G=-Q) (θ:ℝ):
    zQ1b G Q θ∈zQi ι:=by
  set s:ℂ:=(Real.sin θ:ℂ) with hs
  set d:ℂ:=(Real.cos θ:ℂ)-1 with hd
  have hss:star s=s:=by rw [hs];exact Complex.conj_ofReal _
  have hds:star d=d:=by rw [hd,star_sub,star_one,Complex.star_def,Complex.conj_ofReal]
  have key:2*d+s^2+d^2=0:=by
    have h:=congrArg (fun x:ℝ=>(x:ℂ)) (Real.cos_sq_add_sin_sq θ)
    simp only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one] at h
    rw [hd,hs]
    linear_combination h
  have hct:(zQ1b G Q θ)ᴴ=1-s•G+d•Q:=by
    simp only [zQ1b,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      hG,hQ,<-hs,<-hd,hss,hds,smul_neg]
    abel
  have e1:(zQ1b G Q θ)ᴴ*zQ1b G Q θ=1+(2*d+s^2+d^2)•Q:=by
    rw [hct]
    simp only [zQ1b,<-hs,<-hd,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,hGG,hGQ,hQG,hQQ,smul_neg,
      smul_smul]
    module
  have e2:zQ1b G Q θ*(zQ1b G Q θ)ᴴ=1+(2*d+s^2+d^2)•Q:=by
    rw [hct]
    simp only [zQ1b,<-hs,<-hd,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,hGG,hGQ,hQG,hQQ,smul_neg,
      smul_smul]
    module
  refine ⟨?_,?_⟩
  · rw [e1,key,zero_smul,add_zero]
  · rw [e2,key,zero_smul,add_zero]
open Matrix in
lemma zQin (G H:Matrix ι ι ℂ):drho p (G+H)=drho p G+drho p H:=by
 ext I J;simp [drho,mul_add,Finset.sum_add_distrib]
open Matrix in
lemma zQ5e (c:ℂ) (G:Matrix ι ι ℂ):drho p (c•G)=c•drho p G:=by
 ext I J;simp [drho,Finset.mul_sum,mul_left_comm]
lemma zQio (G H:Matrix ι ι ℂ):drho p (G-H)=drho p G-drho p H:=by
 rw [sub_eq_add_neg,zQin,<-neg_one_smul ℂ H,zQ5e,neg_one_smul,<-sub_eq_add_neg]
lemma zQ3y (a b:ι) (c:ℂ):Matrix.single a b (-c)=-Matrix.single a b c:=by
 ext x y
 simp only [Matrix.single_apply,Matrix.neg_apply]
 split_ifs<;>simp
lemma zQ4y {X:Matrix (Fin p->ι) (Fin p->ι) ℂ}
    (hX:∀ W∈zQi ι,zQm p W*X=X*zQm p W) (a b:ι):
    drho p (Matrix.single a b 1)*X=X*drho p (Matrix.single a b 1):=by
  by_cases hab:a=b
  · subst hab
    have h:=zQ7e hX (Complex.I•Matrix.single a a 1) (Matrix.single a a 1)
      (zQ7f _ _ (by simp [Matrix.conjTranspose_smul,zQ3y]) (by simp) (by simp)
        (by simp [Matrix.smul_mul]) (by simp [Matrix.mul_smul])
        (by simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul,zQ3y]))
    rw [zQ5e,Matrix.smul_mul,Matrix.mul_smul] at h
    exact smul_right_injective _ Complex.I_ne_zero h
  · have hba:b≠a:=Ne.symm hab
    set Q:Matrix ι ι ℂ:=Matrix.single a a 1+Matrix.single b b 1 with hQ
    have hQQ:Q*Q=Q:=by
      simp [hQ,Matrix.add_mul,Matrix.mul_add,hab,hba]
    have h1:=zQ7e hX (Matrix.single b a 1-Matrix.single a b 1) Q
      (zQ7f _ _ (by simp [Matrix.conjTranspose_sub,sub_eq_add_neg])
        (by simp [hQ,Matrix.conjTranspose_add]) hQQ
        (by simp [hQ,Matrix.sub_mul,Matrix.mul_add,hab,hba]<;>abel)
        (by simp [hQ,Matrix.add_mul,Matrix.mul_sub,hab,hba]<;>abel)
        (by simp [hQ,Matrix.sub_mul,Matrix.mul_sub,hab,hba]<;>abel))
    have h2:=zQ7e hX (Complex.I•(Matrix.single a b 1+Matrix.single b a 1)) Q
      (zQ7f _ _ (by simp [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,zQ3y]<;>abel)
        (by simp [hQ,Matrix.conjTranspose_add]) hQQ
        (by simp [hQ,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_add,hab,hba]<;>abel)
        (by simp [hQ,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,hab,hba]<;>abel)
        (by simp [hQ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_mul,Matrix.mul_add,
          hab,hba,zQ3y]<;>abel))
    have e:Matrix.single a b (1:ℂ)=((1/2:ℂ)•((Complex.I*-1)•(Complex.I•
        (Matrix.single a b 1+Matrix.single b a 1))-(Matrix.single b a 1-Matrix.single a b 1))):=by
      have:Complex.I*-1*Complex.I=1:=by rw [mul_comm,<-mul_assoc,Complex.I_mul_I];ring
      rw [smul_smul,this,one_smul]
      module
    rw [e,zQ5e,zQio,zQ5e,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,h1,h2]
lemma zQ9k (a:ι) (I J:Fin p->ι):
    drho p (Matrix.single a a 1) I J=
      if I=J then ((Finset.univ.filter fun s=>I s=a).card:ℂ) else 0:=by
  simp only [drho,Matrix.of_apply,Matrix.single_apply,Matrix.one_apply]
  split_ifs with hIJ
  · subst hIJ
    simp only [if_true,Finset.prod_const_one,one_mul,and_self]
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun s _=>?_
    by_cases h:a=I s<;>simp [h,eq_comm]
  · refine Finset.sum_eq_zero fun s _=>?_
    by_cases h:a=I s∧a=J s
    · obtain ⟨h1,h2⟩:=h
      have:∃ t∈Finset.univ.erase s,I t≠J t:=by
        by_contra hc
        push Not at hc
        apply hIJ
        funext t
        by_cases hts:t=s
        · subst hts;rw [←h1,<-h2]
        · exact hc t (Finset.mem_erase.mpr ⟨hts,Finset.mem_univ t⟩)
      obtain ⟨t,ht,hne⟩:=this
      rw [Finset.prod_eq_zero ht (by simp [hne])]
      simp
    · simp [h]
lemma zQ9l {X:Matrix (Fin p->ι) (Fin p->ι) ℂ}
    (hX:∀ W∈zQi ι,zQm p W*X=X*zQm p W) (I J:Fin p->ι) (hIJ:X I J≠0)
    (a:ι):(Finset.univ.filter fun s=>I s=a).card=(Finset.univ.filter fun s=>J s=a).card:=by
  have h:=congrFun (congrFun (zQ4y hX a a) I) J
  simp only [Matrix.mul_apply,zQ9k,ite_mul,zero_mul,mul_ite,mul_zero] at h
  rw [Finset.sum_ite_eq,Finset.sum_ite_eq'] at h
  simp only [Finset.mem_univ,if_true] at h
  have h2:(((Finset.univ.filter fun s=>I s=a).card:ℂ)-(Finset.univ.filter fun s=>J s=a).card)
      *X I J=0:=by rw [sub_mul];rw [h];ring
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact_mod_cast sub_eq_zero.mp h3
  · exact absurd h3 hIJ
lemma zQ6b {v:Fin p->ι} (hv:Function.Injective v) (K:Fin p->ι)
    (hc:∀ a,(Finset.univ.filter fun s=>K s=a).card=(Finset.univ.filter fun s=>v s=a).card):
    ∃ σ:Equiv.Perm (Fin p),K=v∘σ:=by
  have hmem:∀ s,∃ t,v t=K s:=by
    intro s
    have h:=hc (K s)
    have hpos:0<(Finset.univ.filter fun t=>K t=K s).card:=
      Finset.card_pos.mpr ⟨s,by simp⟩
    rw [h] at hpos
    obtain ⟨t,ht⟩:=Finset.card_pos.mp hpos
    exact ⟨t,(Finset.mem_filter.mp ht).2⟩
  choose f hf using hmem
  have hK:∀ s s',K s=K s'->s=s':=by
    intro s s' hss
    by_contra hne
    have h:=hc (K s)
    have h1:(Finset.univ.filter fun t=>v t=K s).card<=1:=by
      rw [Finset.card_le_one]
      intro x hx y hy
      exact hv ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have h2:2<=(Finset.univ.filter fun t=>K t=K s).card:=by
      have:({s,s'}:Finset (Fin p))⊆Finset.univ.filter fun t=>K t=K s:=by
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl<;>simp [hss]
      calc 2=({s,s'}:Finset (Fin p)).card:=(Finset.card_pair hne).symm
        _<=_:=Finset.card_le_card this
    omega
  have finj:Function.Injective f:=by
    intro s s' h
    apply hK
    rw [←hf s,<-hf s',h]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj),?_⟩
  funext s
  simp [hf]
lemma zQ95 {v:(Fin p->ι)×(Fin p->ι)->ℂ}
 (hv:v∈commutant (zQ2e p '' zQi ι)):
 ∀ W∈zQi ι,zQm p W*zQe v=zQe v*zQm p W:=
 fun W hW=>hv _ ⟨W,hW,rfl⟩
lemma zQ7g (π:Equiv.Perm ι) (I J:Fin p->ι):
 zQm p (zQk π) I J=if I=π∘J then 1 else 0:=by
 simp only [zQm,zQk,Matrix.of_apply]
 split_ifs with h
 · subst h;simp
 · obtain ⟨s,hs⟩:∃ s,I s≠π (J s):=by
      by_contra hc;push Not at hc;exact h (funext hc)
   exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
lemma zQip {X:Matrix (Fin p->ι) (Fin p->ι) ℂ}
 (hX:∀ W∈zQi ι,zQm p W*X=X*zQm p W) (π:Equiv.Perm ι) (K J:Fin p->ι):
 X K (π∘J)=X (π.symm∘K) J:=by
 have h:=congrFun (congrFun (hX (zQk π) (zQ3x π)) K) J
 simp only [Matrix.mul_apply,zQ7g,ite_mul,one_mul,zero_mul,mul_ite,mul_one,
  mul_zero] at h
 have e1:∀ L:Fin p->ι,(K=π∘ L)↔(L=π.symm∘K):=by
  intro L;constructor
  · rintro rfl;funext s;simp
  · rintro rfl;funext s;simp
 simp_rw [e1] at h
 rw [Finset.sum_ite_eq',Finset.sum_ite_eq'] at h
 simp only [Finset.mem_univ,if_true] at h
 exact h.symm
lemma zQ9m {v J:Fin p->ι} (hv:Function.Injective v) (hJ:Function.Injective J):
 ∃ π:Equiv.Perm ι,J=π∘v:=by
 classical
 let e:{x//x∈Set.range v}≃{x//x∈Set.range J}:=
  (Equiv.ofInjective v hv).symm.trans (Equiv.ofInjective J hJ)
 refine ⟨e.extendSubtype,?_⟩
 funext s
 simp only [Function.comp_apply]
 rw [Equiv.extendSubtype_apply_of_mem e (v s) ⟨s,rfl⟩]
 simp [e]
lemma zQal {J:Fin p->ι} {s0:Fin p} {b:ι} (hb:∀ t,J t≠b) (L:Fin p->ι):
    drho p (Matrix.single (J s0) b 1) L (Function.update J s0 b)=if L=J then 1 else 0:=by
  simp only [drho,Matrix.of_apply]
  rw [Finset.sum_eq_single s0]
  · simp only [Function.update_self,Matrix.single_apply,and_true]
    have zQ1w:(∏ t∈Finset.univ.erase s0,(1:Matrix ι ι ℂ) (L t) (Function.update J s0 b t))=
        ∏ t∈Finset.univ.erase s0,(if L t=J t then (1:ℂ) else 0):=by
      refine Finset.prod_congr rfl fun t ht=>?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ht),Matrix.one_apply]
    rw [zQ1w]
    by_cases hLJ:L=J
    · subst hLJ;simp
    · rw [if_neg hLJ]
      obtain ⟨u,hu⟩:∃ u,L u≠J u:=by
        by_contra hc;push Not at hc;exact hLJ (funext hc)
      by_cases hus:u=s0
      · subst hus;simp [Ne.symm hu]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hus,Finset.mem_univ u⟩) (by simp [hu]),
          zero_mul]
  · intro s _ hs
    rw [Function.update_of_ne hs,Matrix.single_apply,if_neg (fun h=>hb s h.2.symm),mul_zero]
  · simp
theorem zQ5u (hp:p<=Fintype.card ι):
    commutant (zQ2e p '' zQi ι)<=
      Submodule.span ℂ (Set.range (zQ1s (ι:=ι) (p:=p))):=by
  classical
  intro v hv
  have hX:=zQ95 hv
  obtain ⟨v0,hv0⟩:∃ v0:Fin p->ι,Function.Injective v0:=by
    have:Fintype.card (Fin p)<=Fintype.card ι:=by simpa using hp
    obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le this
    exact ⟨f,f.injective⟩
  set c:Equiv.Perm (Fin p)->ℂ:=fun σ=>zQe v (v0∘σ) v0 with hc
  set w:(Fin p->ι)×(Fin p->ι)->ℂ:=∑ σ,c σ•zQ1s σ with hw
  have zQmb:w∈Submodule.span ℂ (Set.range (zQ1s (ι:=ι) (p:=p))):=
    Submodule.sum_mem _ fun σ _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ,rfl⟩)
  have zQnk:w∈commutant (zQ2e p '' zQi ι):=
    Submodule.sum_mem _ fun σ _=>Submodule.smul_mem _ _ (zQ5s σ)
  suffices hvw:v=w by rw [hvw];exact zQmb
  have hY:v-w∈commutant (zQ2e p '' zQi ι):=Submodule.sub_mem _ hv zQnk
  have hYc:=zQ95 hY
  have zQnl:∀ K,w (K,v0)=∑ σ,c σ*(if K=v0∘σ then 1 else 0):=by
    intro K
    simp only [hw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zQ1s]
  have col0:∀ K,zQe (v-w) K v0=0:=by
    intro K
    simp only [zQ2d,Pi.sub_apply,zQnl]
    by_cases hK:∃ σ0:Equiv.Perm (Fin p),K=v0∘σ0
    · obtain ⟨σ0,rfl⟩:=hK
      rw [Finset.sum_eq_single σ0]
      · simp [hc]
      · intro σ _ hσ
        have:v0∘σ0≠v0∘σ:=by
          intro h;apply hσ;refine Equiv.ext fun s=>?_
          have:=congrFun h s
          simp only [Function.comp_apply] at this
          exact (hv0 this).symm
        simp [this]
      · simp
    · have zQnm:zQe v K v0=0:=by
        by_contra hne
        exact hK (zQ6b hv0 K (zQ9l hX K v0 hne))
      have hs:∑ σ,c σ*(if K=v0∘σ then (1:ℂ) else 0)=0:=
        Finset.sum_eq_zero fun σ _=>by
          rw [if_neg (fun h=>hK ⟨σ,h⟩),mul_zero]
      rw [hs]
      simpa using zQnm
  have colInj:∀ K J,Function.Injective J->zQe (v-w) K J=0:=by
    intro K J hJ
    obtain ⟨π,rfl⟩:=zQ9m hv0 hJ
    rw [zQip hYc π K v0,col0]
  have colAll : ∀ (m:ℕ) (J:Fin p->ι),p-(Finset.univ.image J).card=m->
      ∀ K,zQe (v-w) K J=0:=by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih=>
      intro J hm K
      by_cases hinj:Function.Injective J
      · exact colInj K J hinj
      · have hlt:(Finset.univ.image J).card<p:=by
          by_contra hge
          push Not at hge
          apply hinj
          have hle:(Finset.univ.image J).card<=Finset.univ.card:=Finset.card_image_le
          have heq:(Finset.univ.image J).card=(Finset.univ:Finset (Fin p)).card:=by
            simp only [Finset.card_univ,Fintype.card_fin] at hle ⊢;omega
          intro x y hxy
          exact Finset.card_image_iff.mp heq (Finset.mem_coe.mpr (Finset.mem_univ x))
            (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy
        obtain ⟨s0,s1,hs01,hJs⟩:∃ s0 s1,s0≠s1∧J s0=J s1:=by
          by_contra hc;push Not at hc
          exact hinj fun x y hxy=>by_contra fun hne=>hc x y hne hxy
        obtain ⟨b,hb⟩:∃ b,b∉Finset.univ.image J:=by
          by_contra hc;push Not at hc
          have:(Finset.univ:Finset ι)⊆Finset.univ.image J:=fun x _=>hc x
          have:=Finset.card_le_card this
          rw [Finset.card_univ] at this
          omega
        have hb':∀ t,J t≠b:=fun t ht=>hb (Finset.mem_image.mpr ⟨t,Finset.mem_univ t,ht⟩)
        set J':=Function.update J s0 b with hJ'
        have himg:Finset.univ.image J'=insert b (Finset.univ.image J):=by
          ext x
          simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
          constructor
          · rintro ⟨t,rfl⟩
            by_cases ht:t=s0
            · subst ht;left;simp [hJ']
            · right;exact ⟨t,by simp [hJ',Function.update_of_ne ht]⟩
          · rintro (rfl | ⟨t,rfl⟩)
            · exact ⟨s0,by simp [hJ']⟩
            · by_cases ht:t=s0
              · subst ht
                exact ⟨s1,by rw [hJ',Function.update_of_ne hs01.symm];exact hJs.symm⟩
              · exact ⟨t,by simp [hJ',Function.update_of_ne ht]⟩
        have zQjz:(Finset.univ.image J').card=(Finset.univ.image J).card+1:=by
          rw [himg,Finset.card_insert_of_notMem hb]
        have hm':p-(Finset.univ.image J').card< m:=by omega
        have zQnn:=ih _ hm' J' rfl
        have key:=congrFun (congrFun (zQ4y hYc (J s0) b) K) J'
        rw [Matrix.mul_apply,Matrix.mul_apply,hJ'] at key
        simp only [zQal hb',mul_ite,mul_one,mul_zero] at key
        rw [Finset.sum_ite_eq'] at key
        simp only [Finset.mem_univ,if_true] at key
        rw [←key]
        refine Finset.sum_eq_zero fun L _=>?_
        rw [←hJ',zQnn L,mul_zero]
  funext q
  have h:=colAll _ q.2 rfl q.1
  simp only [zQ2d,Pi.sub_apply] at h
  exact sub_eq_zero.mp h
lemma zQ4o (hp:p<=Fintype.card ι):
 LinearIndependent ℂ (zQ1s (ι:=ι) (p:=p)):=by
 classical
 obtain ⟨v0,hv0⟩:∃ v0:Fin p->ι,Function.Injective v0:=by
  have:Fintype.card (Fin p)<=Fintype.card ι:=by simpa using hp
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le this
  exact ⟨f,f.injective⟩
 rw [linearIndependent_iff']
 intro s g hg τ hτ
 have h:=congrFun hg (v0∘τ,v0)
 simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zQ1s,Pi.zero_apply,mul_ite,
  mul_one,mul_zero] at h
 rw [Finset.sum_eq_single τ] at h
 · simpa using h
 · intro σ _ hσ
   rw [if_neg]
   intro he
   apply hσ
   refine Equiv.ext fun x=>?_
   have:=congrFun he x
   simp only [Function.comp_apply] at this
   exact (hv0 this).symm
 · intro h';exact absurd hτ h'
theorem zQ8m (hp:p<=Fintype.card ι):
 commutant (zQ2e p '' zQi ι)=
  Submodule.span ℂ (Set.range (zQ1s (ι:=ι) (p:=p))):=
 le_antisymm (zQ5u hp)
  (Submodule.span_le.mpr (by rintro _ ⟨σ,rfl⟩;exact zQ5s σ))
end
end OMA.HaarProj
end
section
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace OMA.P_arxiv_2409_03687
open OMA.S_arxiv_2409_03687
noncomputable local instance instMSU (n:ℕ):MeasurableSpace (UGroup n):=borel (UGroup n)
local instance instBSU (n:ℕ):BorelSpace (UGroup n):=⟨rfl⟩
noncomputable def F (s:ℂ) (y:ℂ):ℂ:=Complex.cpow (‖y‖ :ℂ) (2*s)
lemma zQ7h (s:ℂ):Measurable (F s):=by
 unfold F
 have h:Measurable fun y:ℂ=>((‖y‖ :ℝ):ℂ):=
  Complex.measurable_ofReal.comp (measurable_norm:Measurable fun y:ℂ=> ‖y‖)
 exact h.pow_const (2*s)
lemma zQeu (y:ℂ):F 0 y=1:=by simp [F]
lemma zQ7i {s:ℂ} (hs:s≠0):F s 0=0:=by
 simp only [F,norm_zero,Complex.ofReal_zero]
 exact Complex.zero_cpow (mul_ne_zero two_ne_zero hs)
lemma zQdl {s y:ℂ} (hy:y≠0): ‖F s y‖ = ‖y‖ ^(2*s.re):=by
 have h:(0:ℝ)< ‖y‖ :=norm_pos_iff.mpr hy
 have:=Complex.norm_cpow_eq_rpow_re_of_pos h (2*s)
 simpa [F,Complex.mul_re] using this
lemma zQbg (s:ℂ) {y:ℂ} (hy:y≠0):ContinuousAt (F s) y:=by
 have h:(0:ℝ)< ‖y‖ :=norm_pos_iff.mpr hy
 have h1:ContinuousAt (fun y:ℂ=>(‖y‖ :ℂ)) y:=
  (Complex.continuous_ofReal.comp continuous_norm).continuousAt
 have h2:(‖y‖ :ℂ)∈Complex.slitPlane:=Complex.ofReal_mem_slitPlane.mpr h
 exact h1.cpow continuousAt_const h2
lemma zQev {x r q₁ q₂:ℝ} (hx:0<x) (h₁:q₁<=r) (h₂:r<=q₂):
 x^r<=x^q₁+x^q₂:=by
 rcases le_total x 1 with h | h
 · have:=Real.rpow_le_rpow_of_exponent_ge hx h h₁
   linarith [Real.rpow_nonneg hx.le q₂]
 · have:=Real.rpow_le_rpow_of_exponent_le h h₂
   linarith [Real.rpow_nonneg hx.le q₁]
lemma zQhn {s:ℂ} (hs:s≠0) {q₁ q₂:ℝ} (h₁:q₁<=2*s.re) (h₂:2*s.re<=q₂) (y:ℂ):
 ‖F s y‖ <= ‖y‖ ^q₁+ ‖y‖ ^q₂:=by
 by_cases hy:y=0
 · subst hy;rw [zQ7i hs,norm_zero]
   positivity
 · rw [zQdl hy];exact zQev (norm_pos_iff.mpr hy) h₁ h₂
noncomputable def cut (a b:ℝ) (y:ℂ):ℝ:=
 min 1 (max 0 (2* ‖y‖ /a-1))*min 1 (max 0 (2- ‖y‖ /b))
lemma zQbh (a b:ℝ):Continuous (cut a b):=by
 unfold cut;fun_prop
lemma zQam (a b:ℝ) (y:ℂ):0<=cut a b y:=by
 unfold cut
 apply mul_nonneg<;>exact le_min zero_le_one (le_max_left _ _)
lemma zQ6c (a b:ℝ) (y:ℂ):cut a b y<=1:=by
 unfold cut
 have h1:min 1 (max 0 (2* ‖y‖ /a-1))<=1:=min_le_left _ _
 have h2:min 1 (max 0 (2- ‖y‖ /b))<=1:=min_le_left _ _
 have h3:0<=min 1 (max 0 (2* ‖y‖ /a-1)):=le_min zero_le_one (le_max_left _ _)
 have h4:0<=min 1 (max 0 (2- ‖y‖ /b)):=le_min zero_le_one (le_max_left _ _)
 nlinarith
lemma zQg1 {a b:ℝ} (ha:0<a) (hb:0<b) {y:ℂ} (h1:a<= ‖y‖) (h2: ‖y‖ <=b):
 cut a b y=1:=by
 unfold cut
 have e1:1<=2* ‖y‖ /a-1:=by
  rw [le_sub_iff_add_le,le_div_iff₀ ha];linarith
 have e2:1<=2- ‖y‖ /b:=by
  rw [le_sub_iff_add_le,<-le_sub_iff_add_le',div_le_iff₀ hb];linarith
 rw [min_eq_left (le_trans e1 (le_max_right _ _)),min_eq_left (le_trans e2 (le_max_right _ _)),
  one_mul]
lemma zQ4i {a b:ℝ} (ha:0<a) {y:ℂ} (h: ‖y‖ <=a/2):cut a b y=0:=by
 unfold cut
 have:2* ‖y‖ /a-1<=0:=by
  rw [sub_nonpos,div_le_one ha];linarith
 rw [max_eq_left this,min_eq_right zero_le_one,zero_mul]
lemma zQ8n {a b:ℝ} (hb:0<b) {y:ℂ} (h:2*b<= ‖y‖):cut a b y=0:=by
 unfold cut
 have:2- ‖y‖ /b<=0:=by
  rw [sub_nonpos,le_div_iff₀ hb];linarith
 rw [max_eq_left this,min_eq_right zero_le_one,mul_zero]
lemma zQg2 {s:ℂ} (hs:s≠0) {q₁ q₂ a b:ℝ} (h₁:q₁<2*s.re) (h₂:2*s.re<q₂)
 (ha:0<a) (hb:0<b) (y:ℂ):
 ‖F s y‖ *(1-cut a b y)<=a^(2*s.re-q₁)* ‖y‖ ^q₁+b^(2*s.re-q₂)* ‖y‖ ^q₂:=by
 have hc0:=zQam a b y
 have hc1:=zQ6c a b y
 have hR:0<=a^(2*s.re-q₁)* ‖y‖ ^q₁+b^(2*s.re-q₂)* ‖y‖ ^q₂:=by positivity
 by_cases hy:y=0
 · subst hy;rw [zQ7i hs,norm_zero,zero_mul];positivity
 have hpos:0< ‖y‖ :=norm_pos_iff.mpr hy
 by_cases hin:a<= ‖y‖ ∧ ‖y‖ <=b
 · rw [zQg1 ha hb hin.1 hin.2,sub_self,mul_zero];exact hR
 have hF: ‖F s y‖ *(1-cut a b y)<= ‖y‖ ^(2*s.re):=by
  rw [zQdl hy]
  have:0<= ‖y‖ ^(2*s.re):=Real.rpow_nonneg hpos.le _
  nlinarith
 refine hF.trans ?_
 rcases not_and_or.mp hin with h | h
 · push Not at h
   have e: ‖y‖ ^(2*s.re)= ‖y‖ ^(2*s.re-q₁)* ‖y‖ ^q₁:=by
      rw [←Real.rpow_add hpos];ring_nf
   have e2: ‖y‖ ^(2*s.re-q₁)<=a^(2*s.re-q₁):=
      Real.rpow_le_rpow hpos.le h.le (by linarith)
   have:0<=b^(2*s.re-q₂)* ‖y‖ ^q₂:=by positivity
   rw [e];nlinarith [Real.rpow_nonneg hpos.le q₁]
 · push Not at h
   have e: ‖y‖ ^(2*s.re)= ‖y‖ ^(2*s.re-q₂)* ‖y‖ ^q₂:=by
      rw [←Real.rpow_add hpos];ring_nf
   have e2: ‖y‖ ^(2*s.re-q₂)<=b^(2*s.re-q₂):=
      Real.rpow_le_rpow_of_nonpos hb h.le (by linarith)
   have:0<=a^(2*s.re-q₁)* ‖y‖ ^q₁:=by positivity
   rw [e];nlinarith [Real.rpow_nonneg hpos.le q₂]
lemma zQg3 {s:ℂ} {a b:ℝ} (ha:0<a) (hb:0<b) (y:ℂ):
    ‖F s y*(cut a b y:ℂ)‖ <=(a/2)^(2*s.re)+(2*b)^(2*s.re):=by
  have hc0:=zQam a b y
  have hc1:=zQ6c a b y
  have hR:0<=(a/2)^(2*s.re)+(2*b)^(2*s.re):=by positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc0]
  by_cases h1: ‖y‖ <=a/2
  · rw [zQ4i ha h1,mul_zero];exact hR
  by_cases h2:2*b<= ‖y‖
  · rw [zQ8n hb h2,mul_zero];exact hR
  push Not at h1 h2
  have hy:y≠0:=by
    intro h;subst h;simp at h1;linarith
  rw [zQdl hy]
  have hpos:0< ‖y‖ :=norm_pos_iff.mpr hy
  have key: ‖y‖ ^(2*s.re)<=(a/2)^(2*s.re)+(2*b)^(2*s.re):=by
    rcases le_total 0 (2*s.re) with hr | hr
    · have:=Real.rpow_le_rpow hpos.le h2.le hr
      linarith [Real.rpow_nonneg (by linarith:(0:ℝ)<=a/2) (2*s.re)]
    · have:=Real.rpow_le_rpow_of_nonpos (by linarith) h1.le hr
      linarith [Real.rpow_nonneg (by linarith:(0:ℝ)<=2*b) (2*s.re)]
  have:0<= ‖y‖ ^(2*s.re):=Real.rpow_nonneg hpos.le _
  nlinarith
lemma zQan {s:ℂ} {a b:ℝ} (ha:0<a):
 Continuous (fun y=>F s y*(cut a b y:ℂ)):=by
 rw [continuous_iff_continuousAt]
 intro y
 by_cases hy:y=0
 · subst hy
   apply ContinuousAt.congr (f:=fun _=>(0:ℂ)) continuousAt_const
   have:Metric.ball (0:ℂ) (a/2)∈𝓝 (0:ℂ):=Metric.ball_mem_nhds _ (by linarith)
   filter_upwards [this] with x hx
   rw [Metric.mem_ball,dist_zero_right] at hx
   rw [zQ4i ha hx.le];simp
 · exact (zQbg s hy).mul
      (Complex.continuous_ofReal.comp (zQbh a b)).continuousAt
theorem zQiq (ν:ℕ->ProbabilityMeasure ℂ) (νl:ProbabilityMeasure ℂ)
 (hν:Tendsto ν atTop (𝓝 νl)) (s:ℂ) (q₁ q₂:ℝ) (h₁:q₁<2*s.re) (h₂:2*s.re<q₂)
 (C:ℝ)
 (hb:∀ᶠ n in atTop,∀ q∈({q₁,q₂}:Set ℝ),Integrable (fun y:ℂ=> ‖y‖ ^q) (ν n:Measure ℂ)∧
  ∫ y, ‖y‖ ^q ∂(ν n:Measure ℂ)<=C)
 (hbl:∀ q∈({q₁,q₂}:Set ℝ),Integrable (fun y:ℂ=> ‖y‖ ^q) (νl:Measure ℂ)):
 (∀ᶠ n in atTop,Integrable (F s) (ν n:Measure ℂ))∧
  Tendsto (fun n=>∫ y,F s y ∂(ν n:Measure ℂ)) atTop (𝓝 (∫ y,F s y ∂(νl:Measure ℂ))):=by
 by_cases hs:s=0
 · subst hs
   have hF0:F 0=fun _=>(1:ℂ):=funext zQeu
   rw [hF0]
   refine ⟨Eventually.of_forall fun n=>integrable_const _,?_⟩
   simp only [integral_const,probReal_univ,one_smul]
   exact tendsto_const_nhds
 have hint:∀ μ:Measure ℂ,Integrable (fun y:ℂ=> ‖y‖ ^q₁) μ->
  Integrable (fun y:ℂ=> ‖y‖ ^q₂) μ->Integrable (F s) μ:=by
  intro μ i1 i2
  refine Integrable.mono' (i1.add i2) (zQ7h s).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y=>zQhn hs h₁.le h₂.le y
 have hq₁:q₁∈({q₁,q₂}:Set ℝ):=by simp
 have hq₂:q₂∈({q₁,q₂}:Set ℝ):=by simp
 refine ⟨hb.mono fun n hn=>hint _ (hn q₁ hq₁).1 (hn q₂ hq₂).1,?_⟩
 set C':ℝ:=max C (max (∫ y, ‖y‖ ^q₁ ∂(νl:Measure ℂ)) (∫ y, ‖y‖ ^q₂ ∂(νl:Measure ℂ))) with hC'
 have hC'0:0<=∫ y, ‖y‖ ^q₁ ∂(νl:Measure ℂ):=
  integral_nonneg fun y=>Real.rpow_nonneg (norm_nonneg _) _
 have zQq0:0<=C':=le_trans hC'0 (le_trans (le_max_left _ _) (le_max_right _ _))
 rw [Metric.tendsto_atTop]
 intro ε hε
 set δ:ℝ:=ε/(8*(C'+1)) with hδ
 have hδpos:0<δ:=by positivity
 set r₁:ℝ:=2*s.re-q₁ with hr₁def
 set r₂:ℝ:=2*s.re-q₂ with hr₂def
 have hr₁:0<r₁:=by rw [hr₁def];linarith
 have hr₂:r₂<0:=by rw [hr₂def];linarith
 obtain ⟨a,haδ,ha⟩:∃ a:ℝ,a^r₁<δ∧0<a:=by
  have hA:Tendsto (fun a:ℝ=>a^r₁) (𝓝[>] 0) (𝓝 0):=by
   have:=(Real.continuousAt_rpow_const 0 r₁ (Or.inr hr₁.le)).tendsto
   rw [Real.zero_rpow hr₁.ne'] at this
   exact this.mono_left nhdsWithin_le_nhds
  exact ((hA.eventually (gt_mem_nhds hδpos)).and self_mem_nhdsWithin).exists
 obtain ⟨b,hbδ,hb0⟩:∃ b:ℝ,b^r₂<δ∧0<b:=by
  have hB:Tendsto (fun b:ℝ=>b^r₂) atTop (𝓝 0):=by
   have:=tendsto_rpow_neg_atTop (y:=-r₂) (by linarith)
   simpa using this
  exact ((hB.eventually (gt_mem_nhds hδpos)).and (eventually_gt_atTop 0)).exists
 let g:ℂ→ᵇ ℂ:=BoundedContinuousFunction.ofNormedAddCommGroup
  (fun y=>F s y*(cut a b y:ℂ)) (zQan ha) _ (zQg3 (s:=s) ha hb0)
 have hg:=(ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν g
 obtain ⟨N1,hN1⟩:=(Metric.tendsto_atTop.mp hg) (ε/4) (by positivity)
 obtain ⟨N2,hN2⟩:=eventually_atTop.mp hb
 refine ⟨max N1 N2,fun n hn=>?_⟩
 have hn1:N1<=n:=le_trans (le_max_left _ _) hn
 have hn2:N2<=n:=le_trans (le_max_right _ _) hn
 have tail:∀ μ:Measure ℂ,[IsProbabilityMeasure μ]->Integrable (fun y:ℂ=> ‖y‖ ^q₁) μ->
  Integrable (fun y:ℂ=> ‖y‖ ^q₂) μ->
  ‖∫ y,F s y ∂μ-∫ y,g y ∂μ‖ <=a^r₁*∫ y, ‖y‖ ^q₁ ∂μ+b^r₂*∫ y, ‖y‖ ^q₂ ∂μ:=by
  intro μ _ i1 i2
  have iF:Integrable (F s) μ:=hint μ i1 i2
  have ig:Integrable (fun y=>g y) μ:=g.integrable μ
  rw [←integral_sub iF ig]
  have e:∀ y,F s y-g y=F s y*((1-cut a b y:ℝ):ℂ):=by
   intro y;simp only [g,BoundedContinuousFunction.coe_ofNormedAddCommGroup]
   push_cast;ring
  simp_rw [e]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul,<-integral_const_mul,<-integral_add (i1.const_mul _) (i2.const_mul _)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y=>norm_nonneg _)
   ((i1.const_mul _).add (i2.const_mul _)) (Eventually.of_forall fun y=>?_)
  have h1c:0<=1-cut a b y:=by linarith [zQ6c a b y]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h1c]
  exact zQg2 hs h₁ h₂ ha hb0 y
 have hn2':=hN2 n hn2
 have t1:=tail (ν n:Measure ℂ) (hn2' q₁ hq₁).1 (hn2' q₂ hq₂).1
 have t2:=tail (νl:Measure ℂ) (hbl q₁ hq₁) (hbl q₂ hq₂)
 have m1:∫ y, ‖y‖ ^q₁ ∂(ν n:Measure ℂ)<=C':=le_trans (hn2' q₁ hq₁).2 (le_max_left _ _)
 have m2:∫ y, ‖y‖ ^q₂ ∂(ν n:Measure ℂ)<=C':=le_trans (hn2' q₂ hq₂).2 (le_max_left _ _)
 have m3:∫ y, ‖y‖ ^q₁ ∂(νl:Measure ℂ)<=C':=
  le_trans (le_max_left _ _) (le_max_right _ _)
 have m4:∫ y, ‖y‖ ^q₂ ∂(νl:Measure ℂ)<=C':=
  le_trans (le_max_right _ _) (le_max_right _ _)
 have p1:0<=∫ y, ‖y‖ ^q₁ ∂(ν n:Measure ℂ):=
  integral_nonneg fun y=>Real.rpow_nonneg (norm_nonneg _) _
 have p2:0<=∫ y, ‖y‖ ^q₂ ∂(ν n:Measure ℂ):=
  integral_nonneg fun y=>Real.rpow_nonneg (norm_nonneg _) _
 have p4:0<=∫ y, ‖y‖ ^q₂ ∂(νl:Measure ℂ):=
  integral_nonneg fun y=>Real.rpow_nonneg (norm_nonneg _) _
 have hmid:=hN1 n hn1
 rw [dist_eq_norm] at hmid ⊢
 have key: ‖∫ y,F s y ∂(ν n:Measure ℂ)-∫ y,F s y ∂(νl:Measure ℂ)‖ <=
  ‖∫ y,F s y ∂(ν n:Measure ℂ)-∫ y,g y ∂(ν n:Measure ℂ)‖ +
  ‖∫ y,g y ∂(ν n:Measure ℂ)-∫ y,g y ∂(νl:Measure ℂ)‖ +
  ‖∫ y,F s y ∂(νl:Measure ℂ)-∫ y,g y ∂(νl:Measure ℂ)‖ :=by
  have h1:=norm_sub_le_norm_sub_add_norm_sub (∫ y,F s y ∂(ν n:Measure ℂ))
   (∫ y,g y ∂(ν n:Measure ℂ)) (∫ y,F s y ∂(νl:Measure ℂ))
  have h2:=norm_sub_le_norm_sub_add_norm_sub (∫ y,g y ∂(ν n:Measure ℂ))
   (∫ y,g y ∂(νl:Measure ℂ)) (∫ y,F s y ∂(νl:Measure ℂ))
  rw [norm_sub_rev (∫ y,g y ∂(νl:Measure ℂ))] at h2
  linarith
 have e1:a^r₁*∫ y, ‖y‖ ^q₁ ∂(ν n:Measure ℂ)<=δ*C':=
  mul_le_mul haδ.le m1 p1 hδpos.le
 have e2:b^r₂*∫ y, ‖y‖ ^q₂ ∂(ν n:Measure ℂ)<=δ*C':=
  mul_le_mul hbδ.le m2 p2 hδpos.le
 have e3:a^r₁*∫ y, ‖y‖ ^q₁ ∂(νl:Measure ℂ)<=δ*C':=
  mul_le_mul haδ.le m3 hC'0 hδpos.le
 have e4:b^r₂*∫ y, ‖y‖ ^q₂ ∂(νl:Measure ℂ)<=δ*C':=
  mul_le_mul hbδ.le m4 p4 hδpos.le
 have hδC:4*(δ*C')<=ε/2:=by
  rw [hδ]
  have h0:0<C'+1:=by linarith
  rw [div_mul_eq_mul_div,<-mul_div_assoc,div_le_div_iff₀ (by positivity) two_pos]
  nlinarith
 linarith
end OMA.P_arxiv_2409_03687
end
section
open Polynomial Finset Matrix
namespace OMA.Weyl
def vdm {m:ℕ} (v:Fin m->ℝ):ℝ:=∏ i:Fin m,∏ j∈Ioi i,(v j-v i)
lemma zQp {m:ℕ} (v:Fin m->ℝ):(vandermonde v).det=vdm v:=
 det_vandermonde v
lemma zQ96 {m:ℕ} {v:Fin m->ℝ} (hv:Function.Injective v):vdm v≠0:=by
 unfold vdm
 rw [Finset.prod_ne_zero_iff];intro i _
 rw [Finset.prod_ne_zero_iff];intro j hj
 exact sub_ne_zero.mpr (hv.ne (ne_of_gt (mem_Ioi.mp hj)))
noncomputable def Lb {m:ℕ} (ν:Fin m->ℝ) (i:Fin m):ℝ[X]:=
 ∏ l∈univ.erase i,(X-C (ν l))
lemma zQ8d {m:ℕ} (ν:Fin m->ℝ) (i:Fin m) (x:ℝ):
 (Lb ν i).eval x=∏ l∈univ.erase i,(x-ν l):=by
 simp [Lb,eval_prod]
lemma zQ7j {m:ℕ} (ν:Fin m->ℝ) (i:Fin m):(Lb ν i).natDegree< m:=by
 unfold Lb
 rw [natDegree_prod_of_monic _ _ (fun l _=>monic_X_sub_C _)]
 simp only [natDegree_X_sub_C,sum_const,card_erase_of_mem (mem_univ _),card_univ,
  Fintype.card_fin,smul_eq_mul,mul_one]
 have:=i.pos;omega
noncomputable def Mc {m:ℕ} (ν:Fin m->ℝ):Matrix (Fin m) (Fin m) ℝ:=
 Matrix.of fun k i=>(Lb ν i).coeff k
lemma zQ43 {m:ℕ} (z ν:Fin m->ℝ):
 vandermonde z*Mc ν=Matrix.of fun j i=>(Lb ν i).eval (z j):=by
 ext j i
 simp only [mul_apply,vandermonde_apply,Mc,of_apply]
 rw [eval_eq_sum_range' (zQ7j ν i),
    <-Fin.sum_univ_eq_sum_range (fun k=>(Lb ν i).coeff k*z j^k)]
 exact sum_congr rfl fun k _=>mul_comm _ _
lemma zQ7k {m:ℕ} (ν:Fin m->ℝ) (i j:Fin m):
 (Lb ν i).eval (ν j)=if j=i then ∏ l∈univ.erase i,(ν i-ν l) else 0:=by
 rw [zQ8d]
 split_ifs with h
 · subst h;rfl
 · exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ _⟩) (sub_self _)
lemma zQ4z {m:ℕ} (ν:Fin m->ℝ):
    |∏ i,∏ l∈univ.erase i,(ν i-ν l)| = |vdm ν| ^2:=by
  have zQ2c:∀ i:Fin m,∏ l∈univ.erase i,(ν i-ν l)=
      (∏ l∈Ioi i,(ν i-ν l))*∏ l∈Iio i,(ν i-ν l):=by
    intro i
    have:univ.erase i=Ioi i∪Iio i:=by
      ext l;simp only [mem_erase,mem_univ,and_true,mem_union,mem_Ioi,mem_Iio]
      constructor
      · intro h;rcases lt_or_gt_of_ne h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    rw [this,prod_union]
    rw [Finset.disjoint_left];intro l h1 h2
    exact absurd (lt_trans (mem_Iio.mp h2) (mem_Ioi.mp h1)) (lt_irrefl _)
  simp_rw [zQ2c,prod_mul_distrib,abs_mul,Finset.abs_prod]
  have h2:∏ i:Fin m,∏ l∈Iio i, |ν i-ν l| =∏ l:Fin m,∏ i∈Ioi l, |ν i-ν l| :=by
    rw [Finset.prod_sigma',Finset.prod_sigma']
    refine Finset.prod_bij' (fun p _=>⟨p.2,p.1⟩) (fun p _=>⟨p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp;simp only [mem_sigma,mem_univ,mem_Iio,mem_Ioi,true_and] at hp ⊢;exact hp
    · intro p hp;simp only [mem_sigma,mem_univ,mem_Iio,mem_Ioi,true_and] at hp ⊢;exact hp
    · intro p _;rfl
    · intro p _;rfl
    · intro p _;rfl
  rw [h2,vdm,Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  rw [sq]
  congr 1
  · apply prod_congr rfl;intro i _;apply prod_congr rfl;intro l _;rw [abs_sub_comm]
lemma zQg4 {m:ℕ} (ν:Fin m->ℝ):
 vdm ν*(Mc ν).det=∏ i,∏ l∈univ.erase i,(ν i-ν l):=by
 rw [←zQp,<-det_mul,zQ43]
 have:(Matrix.of fun j i=>(Lb ν i).eval (ν j))=
      diagonal fun i=>∏ l∈univ.erase i,(ν i-ν l):=by
  ext j i
  rw [of_apply,zQ7k,diagonal_apply]
  by_cases h:j=i
  · subst h;simp
  · simp [h]
 rw [this,det_diagonal]
lemma zQg5 {m:ℕ} {ν:Fin m->ℝ} (hν:Function.Injective ν):
 |(Mc ν).det| = |vdm ν| :=by
 have h:=congrArg abs (zQg4 ν)
 rw [abs_mul,zQ4z,sq] at h
 have hne: |vdm ν| ≠0:=abs_ne_zero.mpr (zQ96 hν)
 exact mul_left_cancel₀ hne h
noncomputable def zQ1k {m:ℕ} (z:Fin m->ℝ) (lam:Fin m->ℝ):Fin m->ℝ:=
 fun j=>∏ i,(z j-lam i)
noncomputable def zQ8e {m:ℕ} (z lam:Fin m->ℝ):(Fin m->ℝ)→L[ℝ] (Fin m->ℝ):=
 ContinuousLinearMap.pi fun j=>
  ∑ i,(∏ l∈univ.erase i,(z j-lam l))•(-(ContinuousLinearMap.proj i:
    (Fin m->ℝ)→L[ℝ] ℝ))
lemma zQ6v {m:ℕ} (z lam:Fin m->ℝ):
    HasFDerivAt (zQ1k z) (zQ8e z lam) lam:=by
  rw [hasFDerivAt_pi']
  intro j
  have hg:∀ i∈(univ:Finset (Fin m)),HasFDerivAt (fun x:Fin m->ℝ=>z j-x i)
      (-(ContinuousLinearMap.proj i:(Fin m->ℝ)→L[ℝ] ℝ)) lam:=by
    intro i _
    have h1:HasFDerivAt (fun x:Fin m->ℝ=>x i)
        (ContinuousLinearMap.proj i:(Fin m->ℝ)→L[ℝ] ℝ) lam:=
      hasFDerivAt_apply i lam
    exact h1.const_sub (z j)
  have:=HasFDerivAt.finsetProd hg
  simpa [zQ1k,zQ8e] using this
lemma zQao {m:ℕ} (z lam:Fin m->ℝ):
 LinearMap.toMatrix' (zQ8e z lam:(Fin m->ℝ)→ₗ[ℝ] (Fin m->ℝ))=
      -(vandermonde z*Mc lam):=by
 ext j i
 rw [LinearMap.toMatrix'_apply,zQ43]
 simp only [zQ8e,ContinuousLinearMap.coe_coe,ContinuousLinearMap.pi_apply,
  ContinuousLinearMap.coe_sum',Finset.sum_apply,ContinuousLinearMap.coe_smul',
  Pi.smul_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.proj_apply,
  Pi.single_apply,smul_eq_mul,Matrix.neg_apply,of_apply,zQ8d]
 simp
lemma zQci {m:ℕ} (z:Fin m->ℝ) {lam:Fin m->ℝ} (hlam:Function.Injective lam):
 |(zQ8e z lam).det| = |vdm z| * |vdm lam| :=by
 rw [ContinuousLinearMap.det,<-LinearMap.det_toMatrix',zQao,det_neg,det_mul,
  zQp,abs_mul,abs_mul,zQg5 hlam]
 simp
end OMA.Weyl
end
section
open Finset Matrix
namespace OMA.Weyl
section perm
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def zQk (σ:Equiv.Perm ι):Matrix ι ι ℂ:=Matrix.of fun i j=>if i=σ j then 1 else 0
lemma zQ4g (σ:Equiv.Perm ι) (X:Matrix ι ι ℂ) (i j:ι):
 (zQk σ*X) i j=X (σ.symm i) j:=by
 simp only [Matrix.mul_apply,zQk,Matrix.of_apply,ite_mul,one_mul,zero_mul]
 rw [Finset.sum_eq_single (σ.symm i)]
 · simp
 · intro k _ hk
   have:i≠σ k:=fun h=>hk (by rw [h];simp)
   simp [this]
 · simp
lemma zQ4h (σ:Equiv.Perm ι) (X:Matrix ι ι ℂ) (i j:ι):
 (X*zQk σ) i j=X i (σ j):=by
 simp only [Matrix.mul_apply,zQk,Matrix.of_apply,mul_ite,mul_one,mul_zero]
 rw [Finset.sum_ite_eq']
 simp
lemma zQ3x (σ:Equiv.Perm ι):zQk σ∈Matrix.unitaryGroup ι ℂ:=by
 rw [Matrix.mem_unitaryGroup_iff]
 ext j k
 simp only [Matrix.mul_apply,Matrix.star_apply,zQk,Matrix.of_apply,Matrix.one_apply]
 rw [Finset.sum_eq_single (σ.symm j)]
 · by_cases hjk:j=k
   · simp [hjk]
   · simp [hjk,Ne.symm hjk]
 · intro x _ hx
   have:j≠σ x:=fun h=>hx (by rw [h];simp)
   simp [this]
 · simp
lemma zQ3b (σ:Equiv.Perm ι) (e:ι->ℂ):
    zQk σ*diagonal e*star (zQk σ)=diagonal (e∘σ.symm):=by
  have hs:star (zQk σ)=zQk σ.symm:=by
    ext i j
    simp only [Matrix.star_apply,zQk,Matrix.of_apply]
    by_cases h:j=σ i
    · subst h;simp
    · have:i≠σ.symm j:=fun h'=>h (by rw [h'];simp)
      simp [h,this]
  rw [hs]
  ext i j
  rw [zQ4h,zQ4g,diagonal_apply,diagonal_apply]
  simp only [Function.comp_apply,Equiv.symm_symm]
  by_cases h:i=j
  · subst h;simp
  · simp [h,σ.symm.injective.ne h]
end perm
def zQ2s {n:ℕ} {E:Type*} (ψ:Matrix (Fin n) (Fin n) ℂ->E):Prop:=
 ∀ U∈Matrix.unitaryGroup (Fin n) ℂ,∀ M,ψ (U*M*star U)=ψ M
theorem zQap {n:ℕ} {E:Type*} {H:Matrix (Fin n) (Fin n) ℂ} (hH:H.IsHermitian)
    {lam:Fin n->ℝ} (hlam:Function.Injective lam)
    (hev:∀ i,∃ v:Fin n->ℂ,v≠0∧H*ᵥ v=(lam i:ℂ)•v)
    {ψ:Matrix (Fin n) (Fin n) ℂ->E} (hψ:zQ2s ψ):
    ψ H=ψ (diagonal fun i=>(lam i:ℂ)):=by
  set U:Matrix (Fin n) (Fin n) ℂ:=(hH.eigenvectorUnitary:Matrix (Fin n) (Fin n) ℂ)
  have hU:U∈Matrix.unitaryGroup (Fin n) ℂ:=hH.eigenvectorUnitary.2
  set e:Fin n->ℝ:=hH.eigenvalues
  have zQd9:H=U*diagonal (fun k=>(e k:ℂ))*star U:=by
    have:=hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hmem :∀ i,∃ k,e k=lam i:=by
    intro i
    obtain ⟨v,hv0,hv⟩:=hev i
    set w:=star U*ᵥ v
    have hUU:star U*U=1:=Matrix.mem_unitaryGroup_iff'.mp hU
    have hw:w≠0:=by
      intro h0
      apply hv0
      have:U*ᵥ w=v:=by
        simp only [w,mulVec_mulVec]
        rw [Matrix.mem_unitaryGroup_iff.mp hU,one_mulVec]
      rw [←this,h0,mulVec_zero]
    have hSH:star U*H=diagonal (fun k=>(e k:ℂ))*star U:=by
      rw [zQd9,<-mul_assoc,<-mul_assoc,hUU,one_mul]
    have hDw:diagonal (fun k=>(e k:ℂ))*ᵥ w=(lam i:ℂ)•w:=by
      calc diagonal (fun k=>(e k:ℂ))*ᵥ w=(diagonal (fun k=>(e k:ℂ))*star U)*ᵥ v:=by
            simp only [w,mulVec_mulVec]
        _=(star U*H)*ᵥ v:=by rw [hSH]
        _=star U*ᵥ (H*ᵥ v):=by rw [mulVec_mulVec]
        _=(lam i:ℂ)•w:=by rw [hv,mulVec_smul]
    obtain ⟨k,hk⟩:∃ k,w k≠0:=by
      by_contra h;push Not at h;exact hw (funext h)
    refine ⟨k,?_⟩
    have:=congrFun hDw k
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at this
    have:=mul_right_cancel₀ hk this
    exact_mod_cast this
  choose k hk using hmem
  have kinj:Function.Injective k:=by
    intro i j h
    apply hlam
    rw [←hk i,<-hk j,h]
  have kbij:Function.Bijective k:=kinj.bijective_of_finite
  set σ:Equiv.Perm (Fin n):=Equiv.ofBijective k kbij
  have hD:diagonal (fun i=>(lam i:ℂ))=
      zQk σ.symm*diagonal (fun k=>(e k:ℂ))*star (zQk σ.symm):=by
    rw [zQ3b]
    congr 1
    funext i
    simp only [Function.comp_apply,Equiv.symm_symm,σ,Equiv.ofBijective_apply,hk]
  rw [hD,hψ _ (zQ3x _),zQd9,hψ _ hU]
noncomputable def arrow {N:ℕ} (a:ℝ) (c:Fin N->ℂ) (μ:Fin N->ℝ):
 Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=
 Matrix.of fun i j=>Fin.cases (Fin.cases (a:ℂ) (fun l=>star (c l)) j)
  (fun k=>Fin.cases (c k) (fun l=>if k=l then (μ k:ℂ) else 0) j) i
lemma zQ8o {N:ℕ} (a:ℝ) (c:Fin N->ℂ) (μ:Fin N->ℝ):
 (arrow a c μ).IsHermitian:=by
 ext i j
 refine Fin.cases ?_ (fun k=>?_) i<;>refine Fin.cases ?_ (fun l=>?_) j
 · simp [arrow]
 · simp [arrow]
 · simp [arrow]
 · simp only [arrow,conjTranspose_apply,of_apply,Fin.cases_succ]
   by_cases h:k=l
   · subst h;simp
   · simp [h,Ne.symm h]
noncomputable def zQ35 {N:ℕ} (c:Fin N->ℂ) (μ:Fin N->ℝ) (x:ℝ):Fin (N+1)->ℂ:=
 Fin.cons 1 fun k=>c k/((x:ℂ)-μ k)
lemma zQ9n {N:ℕ} (c:Fin N->ℂ) (μ:Fin N->ℝ) (x:ℝ):zQ35 c μ x≠0:=by
 intro h
 have:=congrFun h 0
 simp [zQ35] at this
theorem zQdm {N:ℕ} (a:ℝ) (c:Fin N->ℂ) (μ:Fin N->ℝ) (x:ℝ)
    (hx:∀ k,x≠μ k)
    (hsec:x=a+∑ l,Complex.normSq (c l)/(x-μ l)):
    arrow a c μ*ᵥ zQ35 c μ x=(x:ℂ)•zQ35 c μ x:=by
  have hne:∀ k,((x:ℂ)-μ k)≠0:=fun k=>by
    rw [←Complex.ofReal_sub];exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hx k))
  ext i
  refine Fin.cases ?_ (fun k=>?_) i
  · simp only [mulVec,dotProduct,arrow,zQ35,of_apply,Fin.sum_univ_succ,Fin.cases_zero,
      Fin.cons_zero,Fin.cons_succ,Fin.cases_succ,Pi.smul_apply,smul_eq_mul,mul_one]
    have key:∀ l,star (c l)*(c l/((x:ℂ)-μ l))=
        ((Complex.normSq (c l):ℝ):ℂ)/((x:ℂ)-μ l):=by
      intro l
      rw [Complex.normSq_eq_conj_mul_self,Complex.star_def,mul_div_assoc]
    simp_rw [key]
    have hc:(x:ℂ)=(a:ℂ)+∑ l,((Complex.normSq (c l):ℝ):ℂ)/((x:ℂ)-μ l):=by
      have:=congrArg (fun r:ℝ=>(r:ℂ)) hsec
      push_cast at this
      exact this
    rw [←hc]
  · simp only [mulVec,dotProduct,arrow,zQ35,of_apply,Fin.sum_univ_succ,Fin.cases_zero,
      Fin.cons_zero,Fin.cons_succ,Fin.cases_succ,Pi.smul_apply,smul_eq_mul,mul_one]
    rw [Finset.sum_eq_single k]
    · simp only [if_true]
      field_simp [hne k]
      ring
    · intro l _ hl;simp [Ne.symm hl]
    · simp
end OMA.Weyl
end
section
open Polynomial Finset Matrix
namespace OMA.Weyl
variable {N:ℕ}
noncomputable def pAQ (μ:Fin N->ℝ) (x:Fin (N+1)->ℝ):ℝ[X]:=
 (X-C (x 0))*∏ k,(X-C (μ k))-∑ l,C (x l.succ)*Lb μ l
lemma zQ50 (μ:Fin N->ℝ) (x:Fin (N+1)->ℝ) (y:ℝ):
 (pAQ μ x).eval y=(y-x 0)*∏ k,(y-μ k)-∑ l,x l.succ*∏ k∈univ.erase l,(y-μ k):=by
 simp [pAQ,eval_prod,eval_finset_sum,zQ8d]
lemma zQ9o (μ:Fin N->ℝ) (x:Fin (N+1)->ℝ):
 (∑ l,C (x l.succ)*Lb μ l).degree<(N:WithBot ℕ):=by
 rw [←mem_degreeLT]
 refine Submodule.sum_mem _ fun l _=>?_
 rw [C_mul']
 refine Submodule.smul_mem _ _ ?_
 rw [mem_degreeLT]
 exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (zQ7j μ l))
lemma zQ18 {m:ℕ} (lam:Fin m->ℝ):
 (∏ i,(X-C (lam i))).Monic∧(∏ i,(X-C (lam i))).degree=((m:ℕ):WithBot ℕ):=by
 have hm:(∏ i,(X-C (lam i))).Monic:=
  monic_prod_of_monic univ (fun i=>X-C (lam i)) fun i _=>monic_X_sub_C (lam i)
 refine ⟨hm,?_⟩
 rw [degree_eq_natDegree hm.ne_zero,natDegree_prod_of_monic univ (fun i=>X-C (lam i))
  fun i _=>monic_X_sub_C (lam i)]
 simp
lemma zQg6 (μ:Fin N->ℝ) (a:ℝ):
 ((X-C a)*∏ k,(X-C (μ k))).Monic∧
      ((X-C a)*∏ k,(X-C (μ k))).degree=((N+1:ℕ):WithBot ℕ):=by
 obtain ⟨hp,hpd⟩:=zQ18 μ
 have hm:((X-C a)*∏ k,(X-C (μ k))).Monic:=(monic_X_sub_C a).mul hp
 refine ⟨hm,?_⟩
 rw [degree_mul,degree_X_sub_C,hpd]
 norm_cast
 omega
lemma zQ44 (μ:Fin N->ℝ) (x:Fin (N+1)->ℝ):
    (pAQ μ x).Monic∧(pAQ μ x).degree=((N+1:ℕ):WithBot ℕ):=by
  obtain ⟨hm,hd⟩:=zQg6 μ (x 0)
  have hlt:(∑ l,C (x l.succ)*Lb μ l).degree<
      ((X-C (x 0))*∏ k,(X-C (μ k))).degree:=by
    rw [hd]
    refine lt_trans (zQ9o μ x) ?_
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N)
  refine ⟨hm.sub_of_left hlt,?_⟩
  rw [pAQ,degree_sub_eq_left_of_degree_lt hlt,hd]
lemma zQ1p {p q:ℝ[X]} {n:ℕ} (hp:p.Monic) (hq:q.Monic)
 (hpd:p.degree=(n:WithBot ℕ)) (hqd:q.degree=(n:WithBot ℕ)):
 (p-q).degree<(n:WithBot ℕ):=by
 have:=degree_sub_lt (hpd.trans hqd.symm) hp.ne_zero (hp.leadingCoeff.trans hq.leadingCoeff.symm)
 rwa [hpd] at this
noncomputable def zQn (μ:Fin N->ℝ) (z:Fin (N+1)->ℝ) (x:Fin (N+1)->ℝ):
 Fin (N+1)->ℝ:=fun j=>(pAQ μ x).eval (z j)
theorem zQ5a (μ:Fin N->ℝ) {z:Fin (N+1)->ℝ} (hz:Function.Injective z)
 (x lam:Fin (N+1)->ℝ) (h:zQn μ z x=zQ1k z lam):
 pAQ μ x=∏ i,(X-C (lam i)):=by
 obtain ⟨hm1,hd1⟩:=zQ44 μ x
 obtain ⟨hm2,hd2⟩:=zQ18 lam
 by_contra hne
 have zQr:pAQ μ x-∏ i,(X-C (lam i))≠0:=sub_ne_zero.mpr hne
 have hlt:(pAQ μ x-∏ i,(X-C (lam i))).degree<(N+1:ℕ):=by
  exact zQ1p hm1 hm2 hd1 hd2
 apply hne
 refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.image z) ?_ ?_
 · rw [card_image_of_injective _ hz,card_univ,Fintype.card_fin];exact hlt
 · intro y hy
   obtain ⟨j,_,rfl⟩:=mem_image.mp hy
   have:=congrFun h j
   simp only [zQn,zQ1k] at this
   rw [this,eval_prod]
   simp
theorem zQaq (μ:Fin N->ℝ) (x:Fin (N+1)->ℝ) {y:ℝ} (hy:(pAQ μ x).eval y=0)
 (hyμ:∀ k,y≠μ k):y=x 0+∑ l,x l.succ/(y-μ l):=by
 rw [zQ50] at hy
 have hP:∏ k,(y-μ k)≠0:=prod_ne_zero_iff.mpr fun k _=>sub_ne_zero.mpr (hyμ k)
 have key:∀ l,x l.succ*∏ k∈univ.erase l,(y-μ k)=
  (x l.succ/(y-μ l))*∏ k,(y-μ k):=by
  intro l
  rw [←mul_prod_erase univ (fun k=>y-μ k) (mem_univ l)]
  field_simp [sub_ne_zero.mpr (hyμ l)]
 simp_rw [key,<-sum_mul] at hy
 have:(y-x 0-∑ l,x l.succ/(y-μ l))*∏ k,(y-μ k)=0:=by rw [←hy];ring
 rcases mul_eq_zero.mp this with h | h
 · linarith
 · exact absurd h hP
theorem zQ9p {E:Type*} (μ:Fin N->ℝ) {z:Fin (N+1)->ℝ} (hz:Function.Injective z)
 (x lam:Fin (N+1)->ℝ) (h:zQn μ z x=zQ1k z lam) (hq:∀ l:Fin N,0<=x l.succ)
 (hlam:Function.Injective lam) (hlμ:∀ i k,lam i≠μ k)
 {ψ:Matrix (Fin (N+1)) (Fin (N+1)) ℂ->E} (hψ:zQ2s ψ):
 ψ (arrow (x 0) (fun l:Fin N=>(Real.sqrt (x l.succ):ℂ)) μ)=ψ (diagonal fun i=>(lam i:ℂ)):=by
 have hp:=zQ5a μ hz x lam h
 refine zQap (zQ8o _ _ _) hlam (fun i=>?_) hψ
 refine ⟨zQ35 (fun l:Fin N=>(Real.sqrt (x l.succ):ℂ)) μ (lam i),zQ9n _ _ _,
  zQdm _ _ _ _ (hlμ i) ?_⟩
 have zQh7:(pAQ μ x).eval (lam i)=0:=by
  rw [hp,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)
 have:=zQaq μ x zQh7 (hlμ i)
 convert this using 3 with l
 rw [Complex.normSq_ofReal,Real.mul_self_sqrt (hq l)]
end OMA.Weyl
end
section
open Polynomial Finset Matrix Filter
namespace OMA.Weyl
variable {N:ℕ}
def zQx (μ:Fin N->ℝ):Set (Fin (N+1)->ℝ):=
 {lam | ∀ l:Fin N,μ l<lam l.castSucc∧lam l.succ<μ l}
def zQy (N:ℕ):Set (Fin (N+1)->ℝ):={x | ∀ l:Fin N,0<x l.succ}
lemma zQ3h {ι:Type*} [DecidableEq ι] (s:Finset ι) (f:ι->ℝ):
 ∏ i∈s,f i=(-1)^(s.filter (fun i=>f i<0)).card*∏ i∈s, |f i| :=by
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>
   rw [prod_insert ha,prod_insert ha,ih,filter_insert]
   split_ifs with h
   · rw [card_insert_of_notMem (fun h'=>ha (mem_filter.mp h').1),pow_succ,abs_of_neg h];ring
   · rw [abs_of_nonneg (not_lt.mp h)];ring
lemma zQho {μ:Fin N->ℝ} (hμ:StrictAnti μ) (l:Fin N):
 0<(-1)^(l:ℕ)*∏ k∈univ.erase l,(μ l-μ k):=by
 rw [zQ3h]
 have hf:(univ.erase l).filter (fun k=>μ l-μ k<0)=Iio l:=by
  ext k
  simp only [mem_filter,mem_erase,mem_univ,and_true,mem_Iio,sub_neg]
  constructor
  · rintro ⟨_,h⟩;exact hμ.lt_iff_gt.mp h
  · intro h;exact ⟨ne_of_lt h,hμ h⟩
 rw [hf,Fin.card_Iio,<-mul_assoc,<-pow_add,<-two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
 refine prod_pos fun k hk=>abs_pos.mpr (sub_ne_zero.mpr ?_)
 exact hμ.injective.ne (mem_erase.mp hk).1.symm
lemma zQdn {μ:Fin N->ℝ} (hμ:StrictAnti μ) {lam:Fin (N+1)->ℝ} (hl:lam∈zQx μ)
 (l:Fin N) (i:Fin (N+1)) (hi:i<=l.castSucc):μ l<lam i:=by
 have hne:i≠Fin.last N:=fun h=>by
  rw [h] at hi;exact absurd hi (not_le.mpr (Fin.castSucc_lt_last l))
 obtain ⟨i',rfl⟩:=Fin.exists_castSucc_eq.mpr hne
 have hil:i'<=l:=Fin.castSucc_le_castSucc_iff.mp hi
 exact lt_of_le_of_lt (hμ.antitone hil) (hl i').1
lemma zQdo {μ:Fin N->ℝ} (hμ:StrictAnti μ) {lam:Fin (N+1)->ℝ} (hl:lam∈zQx μ)
 (l:Fin N) (i:Fin (N+1)) (hi:l.castSucc< i):lam i<μ l:=by
 have hne:i≠0:=fun h=>by rw [h] at hi;exact absurd hi (Fin.not_lt_zero _)
 obtain ⟨i',rfl⟩:=Fin.exists_succ_eq.mpr hne
 have hil:l<=i':=Fin.castSucc_lt_succ_iff.mp hi
 exact lt_of_lt_of_le (hl i').2 (hμ.antitone hil)
lemma zQdp {μ:Fin N->ℝ} (hμ:StrictAnti μ) {lam:Fin (N+1)->ℝ} (hl:lam∈zQx μ)
 (i:Fin (N+1)) (l:Fin N):lam i≠μ l:=by
 rcases le_or_gt i l.castSucc with h | h
 · exact ne_of_gt (zQdn hμ hl l i h)
 · exact ne_of_lt (zQdo hμ hl l i h)
lemma zQ19 {μ:Fin N->ℝ} {lam:Fin (N+1)->ℝ} (hl:lam∈zQx μ):
 StrictAnti lam:=
 Fin.strictAnti_iff_succ_lt.mpr fun i=>lt_trans (hl i).2 (hl i).1
lemma zQg7 {μ:Fin N->ℝ} (hμ:StrictAnti μ) {lam:Fin (N+1)->ℝ} (hl:lam∈zQx μ)
 (l:Fin N):0<(-1)^((l:ℕ)+1)*∏ i,(μ l-lam i):=by
 rw [zQ3h]
 have hf:univ.filter (fun i=>μ l-lam i<0)=Iic l.castSucc:=by
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_Iic,sub_neg]
  constructor
  · intro h;by_contra h';exact absurd h (not_lt.mpr (zQdo hμ hl l i (not_le.mp h')).le)
  · intro h;exact zQdn hμ hl l i h
 rw [hf,Fin.card_Iic,Fin.coe_castSucc,<-mul_assoc,<-pow_add,<-two_mul,pow_mul,neg_one_sq,
  one_pow,one_mul]
 exact prod_pos fun i _=>abs_pos.mpr (sub_ne_zero.mpr (zQdp hμ hl i l).symm)
lemma cons_injective {μ:Fin N->ℝ} (hμ:Function.Injective μ) {w:ℝ} (hw:∀ k,w≠μ k):
 Function.Injective (Fin.cons w μ:Fin (N+1)->ℝ):=by
 intro i j h
 induction i using Fin.cases with
 | zero=>
   induction j using Fin.cases with
   | zero=>rfl
   | succ j'=>simp at h;exact absurd h (hw j')
 | succ i'=>
   induction j using Fin.cases with
   | zero=>simp at h;exact absurd h.symm (hw i')
   | succ j'=>simp at h;rw [hμ h]
noncomputable def xOf (μ:Fin N->ℝ) (w:ℝ) (lam:Fin (N+1)->ℝ):Fin (N+1)->ℝ:=
 let q:Fin N->ℝ:=fun l=>-(∏ i,(μ l-lam i))/∏ k∈univ.erase l,(μ l-μ k)
 Fin.cons (w-(∏ i,(w-lam i)+∑ l,q l*∏ k∈univ.erase l,(w-μ k))/∏ k,(w-μ k)) q
lemma zQkh {μ:Fin N->ℝ} (hμ:StrictAnti μ) (w:ℝ) {lam:Fin (N+1)->ℝ}
 (hl:lam∈zQx μ):xOf μ w lam∈zQy N:=by
 intro l
 simp only [xOf,Fin.cons_succ]
 have h1:=zQg7 hμ hl l
 have h2:=zQho hμ l
 rw [pow_succ] at h1
 have:-(∏ i,(μ l-lam i))/∏ k∈univ.erase l,(μ l-μ k)=
      ((-1)^(l:ℕ)*(-1)*∏ i,(μ l-lam i))/((-1)^(l:ℕ)*∏ k∈univ.erase l,(μ l-μ k)):=by
  have hpow:((-1:ℝ)^(l:ℕ))≠0:=pow_ne_zero _ (by norm_num)
  field_simp
 rw [this]
 exact div_pos (by linarith) h2
lemma zQki {μ:Fin N->ℝ} (hμ:StrictAnti μ) {w:ℝ} (hw:∀ k,w≠μ k)
    {lam:Fin (N+1)->ℝ} (hl:lam∈zQx μ):
    pAQ μ (xOf μ w lam)=∏ i,(X-C (lam i)):=by
  set x:=xOf μ w lam
  obtain ⟨hm1,hd1⟩:=zQ44 μ x
  obtain ⟨hm2,hd2⟩:=zQ18 lam
  have hz:=cons_injective hμ.injective hw
  refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.image (Fin.cons w μ:Fin (N+1)->ℝ)) ?_ ?_
  · rw [card_image_of_injective _ hz,card_univ,Fintype.card_fin]
    exact zQ1p hm1 hm2 hd1 hd2
  · intro y hy
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    rw [zQ50,eval_prod]
    simp only [eval_sub,eval_X,eval_C]
    refine Fin.cases ?_ (fun l=>?_) j
    · simp only [Fin.cons_zero,x,xOf,Fin.cons_succ]
      have hP:∏ k,(w-μ k)≠0:=prod_ne_zero_iff.mpr fun k _=>sub_ne_zero.mpr (hw k)
      field_simp
      ring
    · simp only [Fin.cons_succ,x,xOf,Fin.cons_zero]
      have h0:∏ k,(μ l-μ k)=0:=prod_eq_zero (mem_univ l) (sub_self _)
      rw [h0,mul_zero,zero_sub,Finset.sum_eq_single l]
      · have hD:∏ k∈univ.erase l,(μ l-μ k)≠0:=
          prod_ne_zero_iff.mpr fun k hk=>sub_ne_zero.mpr (hμ.injective.ne (mem_erase.mp hk).1.symm)
        field_simp
      · intro l' _ hl'
        rw [prod_eq_zero (f:=fun k=>μ l-μ k) (mem_erase.mpr ⟨Ne.symm hl',mem_univ l⟩) (sub_self _),
      mul_zero]
      · simp
end OMA.Weyl
end
section
open Polynomial Finset Matrix Filter
namespace OMA.Weyl
variable {N:ℕ}
lemma zQ6o (μ:Fin N->ℝ) (x:Fin (N+1)->ℝ) (l:Fin N):
    (pAQ μ x).eval (μ l)=-(x l.succ)*∏ k∈univ.erase l,(μ l-μ k):=by
  rw [zQ50]
  have h0:∏ k,(μ l-μ k)=0:=prod_eq_zero (mem_univ l) (sub_self _)
  rw [h0,mul_zero,zero_sub,Finset.sum_eq_single l]
  · ring
  · intro l' _ hl'
    rw [prod_eq_zero (f:=fun k=>μ l-μ k) (mem_erase.mpr ⟨Ne.symm hl',mem_univ l⟩) (sub_self _),
      mul_zero]
  · simp
lemma zQc4 {μ:Fin N->ℝ} (hμ:StrictAnti μ) {x:Fin (N+1)->ℝ} (hx:x∈zQy N)
    (l:Fin N):0<(-1)^((l:ℕ)+1)*(pAQ μ x).eval (μ l):=by
  rw [zQ6o]
  have h1:=zQho hμ l
  have h2:=hx l
  have e:(-1:ℝ)^((l:ℕ)+1)*(-(x l.succ)*∏ k∈univ.erase l,(μ l-μ k))=
      x l.succ*((-1)^(l:ℕ)*∏ k∈univ.erase l,(μ l-μ k)):=by ring
  rw [e];exact mul_pos h2 h1
lemma zQ6p (μ:Fin N->ℝ) (k:Fin N):μ k<=∑ k, |μ k| :=
 le_trans (le_abs_self _) (single_le_sum (fun k _=>abs_nonneg (μ k)) (mem_univ k))
lemma zQ8p (μ:Fin N->ℝ) (k:Fin N):-(∑ k, |μ k|)<=μ k:=by
 have h1:=neg_abs_le (μ k)
 have h2:=single_le_sum (fun k _=>abs_nonneg (μ k)) (mem_univ k)
 linarith
lemma zQir (μ:Fin N->ℝ) (x:Fin (N+1)->ℝ):
 ∃ T,(∀ k,μ k<T)∧0<(pAQ μ x).eval T:=by
 obtain ⟨hm,hd⟩:=zQ44 μ x
 have ht:=Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (pAQ μ x)
  (by rw [hd];exact WithBot.coe_pos.mpr (Nat.succ_pos N)) (by rw [hm.leadingCoeff];exact zero_le_one)
 obtain ⟨T,hT⟩:=((ht.eventually_gt_atTop 0).and (eventually_gt_atTop (∑ k, |μ k|))).exists
 exact ⟨T,fun k=>lt_of_le_of_lt (zQ6p μ k) hT.2,hT.1⟩
lemma zQis (μ:Fin N->ℝ) (x:Fin (N+1)->ℝ) (T:ℝ):
    ∃ B,(∀ k,B<μ k)∧B<T∧0<(-1)^(N+1)*(pAQ μ x).eval B:=by
  obtain ⟨hm,hd⟩:=zQ44 μ x
  have hnd:(pAQ μ x).natDegree=N+1:=natDegree_eq_of_degree_eq_some hd
  set Q:ℝ[X]:=C ((-1:ℝ)^(N+1))*(pAQ μ x).comp (-X)
  have hX:(-X:ℝ[X]).natDegree=1:=by rw [natDegree_neg,natDegree_X]
  have hc:((-1:ℝ)^(N+1))≠0:=pow_ne_zero _ (by norm_num)
  have hQd:Q.natDegree=N+1:=by
    rw [natDegree_C_mul hc,natDegree_comp,hnd,hX,mul_one]
  have hQl:Q.leadingCoeff=1:=by
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by rw [hX];norm_num),hm.leadingCoeff,
      leadingCoeff_neg,leadingCoeff_X,hnd,one_mul,<-mul_pow]
    norm_num
  have ht:=Polynomial.tendsto_atTop_of_leadingCoeff_nonneg Q
    (by rw [degree_eq_natDegree (by intro h;rw [h] at hQl;simp at hQl),hQd];
        exact WithBot.coe_pos.mpr (Nat.succ_pos N))
    (by rw [hQl];exact zero_le_one)
  obtain ⟨t,ht⟩:=((ht.eventually_gt_atTop 0).and
    (eventually_gt_atTop (∑ k, |μ k| + |T|))).exists
  refine ⟨-t,fun k=>?_,?_,?_⟩
  · linarith [zQ8p μ k,abs_nonneg T]
  · linarith [neg_abs_le T,sum_nonneg (fun k (_:k∈(univ:Finset (Fin N)))=>abs_nonneg (μ k))]
  · have:=ht.1
    simp only [Q,eval_mul,eval_C,eval_comp,eval_neg,eval_X] at this
    exact this
theorem zQ6w {μ:Fin N->ℝ} (hμ:StrictAnti μ) {x:Fin (N+1)->ℝ}
    (hx:x∈zQy N):∃ lam∈zQx μ,pAQ μ x=∏ i,(X-C (lam i)):=by
  obtain ⟨T,hTμ,hT⟩:=zQir μ x
  obtain ⟨B,hBμ,hBT,hB⟩:=zQis μ x T
  set p:=pAQ μ x
  let hi:Fin (N+1)->ℝ:=fun i=>if h:(i:ℕ)=0 then T else μ ⟨(i:ℕ)-1,by omega⟩
  let lo:Fin (N+1)->ℝ:=fun i=>if h:(i:ℕ)<N then μ ⟨i,h⟩ else B
  have zQh7:∀ i:Fin (N+1),∃ t∈Set.Ioo (lo i) (hi i),p.eval t=0:=by
    intro i
    set g:ℝ->ℝ:=fun t=>(-1)^(i:ℕ)*p.eval t
    have hgc:Continuous g:=continuous_const.mul p.continuous
    have hghi:0<g (hi i):=by
      simp only [g,hi]
      split_ifs with h
      · rw [h,pow_zero,one_mul];exact hT
      · have:=zQc4 hμ hx ⟨(i:ℕ)-1,by omega⟩
        have e:((⟨(i:ℕ)-1,by omega⟩:Fin N):ℕ)+1=i:=by simp;omega
        rwa [e] at this
    have hglo:g (lo i)<0:=by
      simp only [g,lo]
      split_ifs with h
      · have:=zQc4 hμ hx ⟨i,h⟩
        simp only [pow_succ,Fin.val_mk] at this
        nlinarith
      · have hiN:(i:ℕ)=N:=by omega
        rw [hiN]
        rw [pow_succ] at hB
        nlinarith
    have zQno:lo i<=hi i:=by
      simp only [lo,hi]
      split_ifs with h1 h2 h2
      · exact (hTμ _).le
      · exact (hμ (show (⟨(i:ℕ),h1⟩:Fin N)>⟨(i:ℕ)-1,by omega⟩ from by
          show (i:ℕ)-1<(i:ℕ);omega)).le
      · exact hBT.le
      · exact (hBμ _).le
    obtain ⟨t,ht,hgt⟩:=intermediate_value_Ioo zQno hgc.continuousOn
      (show (0:ℝ)∈Set.Ioo (g (lo i)) (g (hi i)) from ⟨hglo,hghi⟩)
    refine ⟨t,ht,?_⟩
    simp only [g] at hgt
    exact (mul_eq_zero.mp hgt).resolve_left (pow_ne_zero _ (by norm_num))
  choose lam hlam using zQh7
  have zQie:lam∈zQx μ:=by
    intro l
    constructor
    · have:=(hlam l.castSucc).1.1
      simp only [lo,Fin.coe_castSucc,l.isLt,dif_pos] at this
      exact this
    · have:=(hlam l.succ).1.2
      simp only [hi,Fin.val_succ,Nat.add_sub_cancel] at this
      simpa using this
  refine ⟨lam,zQie,?_⟩
  obtain ⟨hm1,hd1⟩:=zQ44 μ x
  obtain ⟨hm2,hd2⟩:=zQ18 lam
  have hinj:Function.Injective lam:=(zQ19 zQie).injective
  refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.image lam) ?_ ?_
  · rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
    exact zQ1p hm1 hm2 hd1 hd2
  · intro y hy
    obtain ⟨j,_,rfl⟩:=mem_image.mp hy
    rw [(hlam j).2,eval_prod]
    exact (prod_eq_zero (mem_univ j) (by simp)).symm
lemma zQ3i (μ:Fin N->ℝ) (z:Fin (N+1)->ℝ) {x lam:Fin (N+1)->ℝ}
 (h:pAQ μ x=∏ i,(X-C (lam i))):zQn μ z x=zQ1k z lam:=by
 funext j
 simp only [zQn,zQ1k,h,eval_prod,eval_sub,eval_X,eval_C]
theorem image_eq {μ:Fin N->ℝ} (hμ:StrictAnti μ) {w:ℝ} (hw:∀ k,w≠μ k):
 zQ1k (Fin.cons w μ) '' zQx μ=zQn μ (Fin.cons w μ) '' zQy N:=by
 ext y
 constructor
 · rintro ⟨lam,hl,rfl⟩
   exact ⟨xOf μ w lam,zQkh hμ w hl,zQ3i μ _ (zQki hμ hw hl)⟩
 · rintro ⟨x,hx,rfl⟩
   obtain ⟨lam,hl,hp⟩:=zQ6w hμ hx
   exact ⟨lam,hl,(zQ3i μ _ hp).symm⟩
end OMA.Weyl
end
section
open Polynomial Finset Matrix MeasureTheory
open scoped ENNReal
namespace OMA.Weyl
variable {N:ℕ}
noncomputable def zQ3j (μ:Fin N->ℝ) (z:Fin (N+1)->ℝ):
 (Fin (N+1)->ℝ)→L[ℝ] (Fin (N+1)->ℝ):=
 ContinuousLinearMap.pi fun j=>
  (-(∏ k,(z j-μ k)))•(ContinuousLinearMap.proj 0:(Fin (N+1)->ℝ)→L[ℝ] ℝ)+
  ∑ l,(-(∏ k∈univ.erase l,(z j-μ k)))•
    (ContinuousLinearMap.proj l.succ:(Fin (N+1)->ℝ)→L[ℝ] ℝ)
lemma zQ7l (μ:Fin N->ℝ) (z x:Fin (N+1)->ℝ) (j:Fin (N+1)):
 zQ3j μ z x j=-(∏ k,(z j-μ k))*x 0+∑ l,-(∏ k∈univ.erase l,(z j-μ k))*x l.succ:=by
 simp [zQ3j]
lemma zQar (μ:Fin N->ℝ) (z x:Fin (N+1)->ℝ):
 zQn μ z x=zQn μ z 0+zQ3j μ z x:=by
 funext j
 simp only [zQn,zQ50,Pi.add_apply,zQ7l,Pi.zero_apply,zero_mul,sum_const_zero,
  sub_zero,neg_mul,sum_neg_distrib]
 rw [show ∑ l,(∏ k∈univ.erase l,(z j-μ k))*x l.succ=∑ l,x l.succ*∏ k∈univ.erase l,(z j-μ k)
  from sum_congr rfl fun l _=>mul_comm _ _]
 ring
lemma zQ6d (μ:Fin N->ℝ) (z x:Fin (N+1)->ℝ):
 HasFDerivAt (zQn μ z) (zQ3j μ z) x:=by
 have e:zQn μ z=fun x=>zQn μ z 0+zQ3j μ z x:=funext (zQar μ z)
 rw [e]
 exact (zQ3j μ z).hasFDerivAt.const_add _
lemma zQ9q (μ:Fin N->ℝ) (z:Fin (N+1)->ℝ):
    LinearMap.toMatrix' (zQ3j μ z:(Fin (N+1)->ℝ)→ₗ[ℝ] (Fin (N+1)->ℝ))=
      Matrix.of fun j i=>Fin.cases (-(∏ k,(z j-μ k)))
        (fun l=>-(∏ k∈univ.erase l,(z j-μ k))) i:=by
  ext j i
  rw [LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe,zQ7l,of_apply]
  induction i using Fin.cases with
  | zero=>
    simp only [Pi.single_eq_same,mul_one,Fin.cases_zero]
    rw [Finset.sum_eq_zero]
    · ring
    · intro l _;rw [Pi.single_eq_of_ne (Fin.succ_ne_zero l),mul_zero]
  | succ i=>
    simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm,mul_zero,zero_add,Fin.cases_succ]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      rw [Pi.single_eq_of_ne (fun h=>hl (Fin.succ_injective _ h)),mul_zero]
    · simp
lemma zQbi {μ:Fin N->ℝ} (hμ:Function.Injective μ) (w:ℝ):
    |(zQ3j μ (Fin.cons w μ)).det| =(∏ k, |w-μ k|)* |vdm μ| ^2:=by
  rw [ContinuousLinearMap.det,<-LinearMap.det_toMatrix',zQ9q,det_succ_column_zero,
    Fin.sum_univ_succ]
  have hz:∀ j:Fin N,(Matrix.of fun j i=>Fin.cases (-(∏ k,((Fin.cons w μ:Fin (N+1)->ℝ) j-μ k)))
      (fun l=>-(∏ k∈univ.erase l,((Fin.cons w μ:Fin (N+1)->ℝ) j-μ k))) i:
        Matrix (Fin (N+1)) (Fin (N+1)) ℝ) j.succ 0=0:=by
    intro j
    simp only [of_apply,Fin.cases_zero,Fin.cons_succ,neg_eq_zero]
    exact prod_eq_zero (mem_univ j) (sub_self _)
  simp only [hz,mul_zero,zero_mul,sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,
    Fin.succAbove_zero]
  have zQr:(Matrix.of fun j i=>Fin.cases (-(∏ k,((Fin.cons w μ:Fin (N+1)->ℝ) j-μ k)))
      (fun l=>-(∏ k∈univ.erase l,((Fin.cons w μ:Fin (N+1)->ℝ) j-μ k))) i:
        Matrix (Fin (N+1)) (Fin (N+1)) ℝ).submatrix Fin.succ Fin.succ=
      diagonal fun l=>-(∏ k∈univ.erase l,(μ l-μ k)):=by
    ext j l
    simp only [submatrix_apply,of_apply,Fin.cases_succ,Fin.cons_succ,diagonal_apply]
    have:=zQ7k μ l j
    rw [zQ8d] at this
    rw [this]
    by_cases h:j=l
    · subst h;simp
    · simp [h]
  have h1: |∏ l,-(∏ k∈univ.erase l,(μ l-μ k))| = |vdm μ| ^2:=by
    rw [Finset.abs_prod];simp_rw [abs_neg];rw [←Finset.abs_prod,zQ4z]
  rw [zQr,det_diagonal,of_apply,Fin.cases_zero,Fin.cons_zero,abs_mul,h1,abs_neg,
    Finset.abs_prod]
lemma zQit (w:ℝ) (μ:Fin N->ℝ):
 vdm (Fin.cons w μ:Fin (N+1)->ℝ)=(∏ k,(μ k-w))*vdm μ:=by
 unfold vdm
 rw [Fin.prod_univ_succ]
 congr 1
 · have:Ioi (0:Fin (N+1))=univ.map (Fin.succEmb N):=by
      ext j
      simp only [mem_Ioi,mem_map,mem_univ,true_and,Fin.coe_succEmb]
      constructor
      · intro h;exact Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp h)
      · rintro ⟨k,rfl⟩;exact Fin.succ_pos k
   rw [this,prod_map]
   simp
 · apply prod_congr rfl;intro i _
   rw [←Fin.map_succEmb_Ioi,prod_map]
   simp
lemma zQdq (w:ℝ) (μ:Fin N->ℝ):
 |vdm (Fin.cons w μ:Fin (N+1)->ℝ)| =(∏ k, |w-μ k|)* |vdm μ| :=by
 rw [zQit,abs_mul,Finset.abs_prod]
 simp_rw [abs_sub_comm]
lemma zQ7m {μ:Fin N->ℝ} (hμ:Function.Injective μ) {w:ℝ} (hw:∀ k,w≠μ k):
    Function.Injective (zQn μ (Fin.cons w μ)):=by
  intro x x' h
  have hq:∀ l:Fin N,x l.succ=x' l.succ:=by
    intro l
    have:=congrFun h l.succ
    simp only [zQn,Fin.cons_succ,zQ6o] at this
    have hD:∏ k∈univ.erase l,(μ l-μ k)≠0:=
      prod_ne_zero_iff.mpr fun k hk=>sub_ne_zero.mpr (hμ.ne (mem_erase.mp hk).1.symm)
    have:=mul_right_cancel₀ hD this
    linarith
  have h0:x 0=x' 0:=by
    have:=congrFun h 0
    simp only [zQn,Fin.cons_zero,zQ50] at this
    simp_rw [hq] at this
    have hP:∏ k,(w-μ k)≠0:=prod_ne_zero_iff.mpr fun k _=>sub_ne_zero.mpr (hw k)
    have:=mul_right_cancel₀ hP (by linarith:(w-x 0)*∏ k,(w-μ k)=(w-x' 0)*∏ k,(w-μ k))
    linarith
  funext i
  induction i using Fin.cases with
  | zero=>exact h0
  | succ l=>exact hq l
lemma zQcj {μ:Fin N->ℝ} {z:Fin (N+1)->ℝ} (hz:Function.Injective z):
    Set.InjOn (zQ1k z) (zQx μ):=by
  intro lam hl lam' hl' h
  have zQk0:∏ i,(X-C (lam i))=∏ i,(X-C (lam' i)):=by
    obtain ⟨hm1,hd1⟩:=zQ18 lam
    obtain ⟨hm2,hd2⟩:=zQ18 lam'
    refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.image z) ?_ ?_
    · rw [card_image_of_injective _ hz,card_univ,Fintype.card_fin]
      exact zQ1p hm1 hm2 hd1 hd2
    · intro y hy
      obtain ⟨j,_,rfl⟩:=mem_image.mp hy
      have:=congrFun h j
      simp only [zQ1k] at this
      simp only [eval_prod,eval_sub,eval_X,eval_C]
      exact this
  have zQmd:Set.range lam=Set.range lam':=by
    have key:∀ (a b:Fin (N+1)->ℝ),∏ i,(X-C (a i))=∏ i,(X-C (b i))->
        Set.range a⊆Set.range b:=by
      intro a b hab y ⟨i,hi⟩
      have h1:(∏ i,(X-C (b i))).eval y=0:=by
        rw [←hab,eval_prod];exact prod_eq_zero (mem_univ i) (by simp [hi])
      rw [eval_prod] at h1
      obtain ⟨j,_,hj⟩:=prod_eq_zero_iff.mp h1
      simp only [eval_sub,eval_X,eval_C,sub_eq_zero] at hj
      exact ⟨j,hj.symm⟩
    exact Set.Subset.antisymm (key _ _ zQk0) (key _ _ zQk0.symm)
  exact ((zQ19 hl).range_inj (zQ19 hl')).mp zQmd
end OMA.Weyl
end
section
open Polynomial Finset Matrix MeasureTheory
open scoped ENNReal
namespace OMA.Weyl
variable {N:ℕ}
lemma zQ97 (N:ℕ):IsOpen (zQy N):=by
 have:zQy N=⋂ l:Fin N,{x:Fin (N+1)->ℝ | 0<x l.succ}:=by
  ext x;simp [zQy]
 rw [this]
 exact isOpen_iInter_of_finite fun l=>isOpen_lt continuous_const (continuous_apply _)
lemma zQ51 (μ:Fin N->ℝ):IsOpen (zQx μ):=by
 have:zQx μ=⋂ l:Fin N,({lam:Fin (N+1)->ℝ | μ l<lam l.castSucc}∩
      {lam | lam l.succ<μ l}):=by
  ext lam;simp [zQx]
 rw [this]
 exact isOpen_iInter_of_finite fun l=>
  (isOpen_lt continuous_const (continuous_apply _)).inter (isOpen_lt (continuous_apply _) continuous_const)
theorem zQiu {μ:Fin N->ℝ} (hμ:StrictAnti μ)
    (ψ:Matrix (Fin (N+1)) (Fin (N+1)) ℂ->ℝ≥0∞) (hψ:zQ2s ψ):
    ENNReal.ofReal |vdm μ| *
        ∫⁻ x in zQy N,ψ (arrow (x 0) (fun l:Fin N=>(Real.sqrt (x l.succ):ℂ)) μ)=
      ∫⁻ lam in zQx μ,ENNReal.ofReal |vdm lam| *ψ (diagonal fun i=>(lam i:ℂ)):=by
  set w:ℝ:=∑ k, |μ k| +1 with zQq1
  have hw:∀ k,w≠μ k:=fun k=>ne_of_gt (by linarith [zQ6p μ k])
  set z:Fin (N+1)->ℝ:=Fin.cons w μ with zQh8
  have hz:Function.Injective z:=cons_injective hμ.injective hw
  set G:(Fin (N+1)->ℝ)->ℝ≥0∞:=
    fun x=>ψ (arrow (x 0) (fun l:Fin N=>(Real.sqrt (x l.succ):ℂ)) μ) with hG
  have zQk1:=zQ7m hμ.injective hw
  set g:(Fin (N+1)->ℝ)->ℝ≥0∞:=fun y=>G (Function.invFun (zQn μ z) y) with hg
  have hgα:∀ x,g (zQn μ z x)=G x:=fun x=>by
    simp only [hg];rw [Function.leftInverse_invFun zQk1 x]
  have h1:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (zQ97 N).measurableSet
    (fun x _=>(zQ6d μ z x).hasFDerivWithinAt) zQk1.injOn g
  have h2:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (zQ51 μ).measurableSet
    (fun lam _=>(zQ6v z lam).hasFDerivWithinAt) (zQcj hz) g
  have himg:=image_eq hμ hw
  rw [←zQh8] at himg
  rw [himg,h1] at h2
  have hgβ:∀ lam∈zQx μ,g (zQ1k z lam)=ψ (diagonal fun i=>(lam i:ℂ)):=by
    intro lam hl
    have hm:zQ1k z lam∈zQn μ z '' zQy N:=by rw [←himg];exact ⟨lam,hl,rfl⟩
    obtain ⟨x,hx,hxl⟩:=hm
    rw [←hxl,hgα]
    exact zQ9p μ hz x lam hxl (fun l=>(hx l).le) (zQ19 hl).injective
      (fun i k=>zQdp hμ hl i k) hψ
  have hP:0<∏ k, |w-μ k| :=prod_pos fun k _=>abs_pos.mpr (sub_ne_zero.mpr (hw k))
  have hV:0< |vdm μ| :=abs_pos.mpr (zQ96 hμ.injective)
  have hL:∫⁻ x in zQy N,ENNReal.ofReal |(zQ3j μ z).det| *g (zQn μ z x)=
      ENNReal.ofReal ((∏ k, |w-μ k|)* |vdm μ|)*(ENNReal.ofReal |vdm μ| *∫⁻ x in zQy N,G x):=by
    simp_rw [hgα]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,zQh8,zQbi hμ.injective,<-mul_assoc,
       <-ENNReal.ofReal_mul (by positivity)]
    congr 2;ring
  have hR:∫⁻ lam in zQx μ,ENNReal.ofReal |(zQ8e z lam).det| *g (zQ1k z lam)=
      ENNReal.ofReal ((∏ k, |w-μ k|)* |vdm μ|)*
        ∫⁻ lam in zQx μ,ENNReal.ofReal |vdm lam| *ψ (diagonal fun i=>(lam i:ℂ)):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (zQ51 μ).measurableSet (fun lam hl=>?_)
    rw [hgβ lam hl,zQci z (zQ19 hl).injective,zQh8,zQdq,<-mul_assoc,
       <-ENNReal.ofReal_mul (by positivity)]
  rw [hL,hR] at h2
  have hne:ENNReal.ofReal ((∏ k, |w-μ k|)* |vdm μ|)≠0:=by
    rw [ne_eq,ENNReal.ofReal_eq_zero,not_le];positivity
  exact (ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).mp h2
end OMA.Weyl
end
section
open Finset Matrix MeasureTheory
open scoped ENNReal
namespace OMA.Weyl
variable {N:ℕ}
def Box (lam:Fin (N+1)->ℝ):Set (Fin N->ℝ):=
 Set.univ.pi fun l=>Set.Ioo (lam l.succ) (lam l.castSucc)
lemma zQfl {lam:Fin (N+1)->ℝ} {μ:Fin N->ℝ}:
 μ∈Box lam↔∀ l,lam l.succ<μ l∧μ l<lam l.castSucc:=by
 simp [Box,Set.mem_pi]
lemma zQ60 {lam:Fin (N+1)->ℝ} (hlam:StrictAnti lam) {μ:Fin N->ℝ}
 (hμ:μ∈Box lam):StrictAnti μ:=by
 intro i j hij
 rw [zQfl] at hμ
 have h1:=(hμ j).2
 have h2:=(hμ i).1
 have h3:lam j.castSucc<=lam i.succ:=hlam.antitone (Fin.succ_le_castSucc_iff.mpr hij)
 linarith
noncomputable def zQ1y (N:ℕ):ℝ:=∏ i:Fin N,(-1:ℝ)^(Ioi i).card
lemma zQdr (N:ℕ):zQ1y N*zQ1y N=1:=by
 unfold zQ1y
 rw [←prod_mul_distrib]
 refine prod_eq_one fun i _=>?_
 rw [←pow_add,<-two_mul,pow_mul];norm_num
lemma zQ6e {μ:Fin N->ℝ} (hμ:StrictAnti μ):vdm μ=zQ1y N* |vdm μ| :=by
 unfold vdm zQ1y
 rw [Finset.abs_prod,<-prod_mul_distrib]
 refine prod_congr rfl fun i _=>?_
 have h:∀ j∈Ioi i,μ j-μ i=-1* |μ j-μ i| :=by
  intro j hj
  rw [abs_of_neg (sub_neg.mpr (hμ (mem_Ioi.mp hj))),neg_mul,one_mul,neg_neg]
 conv_lhs=>rw [prod_congr rfl h]
 rw [prod_mul_distrib,prod_const,Finset.abs_prod]
lemma zQg8 {μ:Fin N->ℝ} (hμ:StrictAnti μ): |vdm μ| =zQ1y N*vdm μ:=by
 have h:=zQ6e hμ
 calc |vdm μ| =(zQ1y N*zQ1y N)* |vdm μ| :=by rw [zQdr,one_mul]
  _=zQ1y N*(zQ1y N* |vdm μ|):=by ring
  _=zQ1y N*vdm μ:=by rw [←h]
theorem zQew (lam:Fin (N+1)->ℝ):
    |(Matrix.of fun (i k:Fin N)=>lam i.castSucc^((k:ℕ)+1)-lam i.succ^((k:ℕ)+1)).det| =
      |vdm lam| :=by
  set V:Matrix (Fin (N+1)) (Fin (N+1)) ℝ:=vandermonde lam
  set T:Matrix (Fin (N+1)) (Fin (N+1)) ℝ:=
    Matrix.of fun i j=>if j=i then 1 else if (j:ℕ)=(i:ℕ)+1 then-1 else 0
  have hT:T.det=1:=by
    rw [det_of_upperTriangular]
    · simp [T]
    · intro i j hij
      simp only [T,of_apply]
      have h1:j≠i:=ne_of_lt hij
      have h2:(j:ℕ)≠(i:ℕ)+1:=by have:(j:ℕ)< i:=hij;omega
      simp [h1,h2]
  have hTV:∀ i k,(T*V) i k=V i k-(if h:(i:ℕ)+1<N+1 then V ⟨i+1,h⟩ k else 0):=by
    intro i k
    rw [mul_apply]
    simp only [T,of_apply,ite_mul,one_mul,neg_mul,zero_mul]
    rw [Finset.sum_ite,Finset.sum_ite]
    simp only [sum_const_zero,add_zero]
    have e1:(univ.filter fun j:Fin (N+1)=>j=i)={i}:=by ext j;simp
    rw [e1,sum_singleton]
    split_ifs with h
    · have e2:((univ.filter fun j:Fin (N+1)=>¬j=i).filter
          fun j:Fin (N+1)=>(j:ℕ)=(i:ℕ)+1)={⟨i+1,h⟩}:=by
        ext j;simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff]
        constructor
        · rintro ⟨_,hj⟩;exact hj
        · intro hj;exact ⟨by omega,hj⟩
      rw [e2,sum_singleton];ring
    · have e2:((univ.filter fun j:Fin (N+1)=>¬j=i).filter
          fun j:Fin (N+1)=>(j:ℕ)=(i:ℕ)+1)=∅:=by
        ext j;simp only [mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false]
        rintro ⟨_,hj⟩;have:=j.isLt;omega
      rw [e2,sum_empty];ring
  have hdet:(T*V).det=vdm lam:=by rw [det_mul,hT,one_mul,zQp]
  rw [det_succ_column (T*V) 0,Fin.sum_univ_castSucc] at hdet
  have hz:∀ i:Fin N,(T*V) i.castSucc 0=0:=by
    intro i
    rw [hTV]
    have h:((i.castSucc:Fin (N+1)):ℕ)+1<N+1:=by simp
    rw [dif_pos h]
    simp [V,vandermonde_apply]
  simp only [hz,mul_zero,zero_mul,sum_const_zero,zero_add] at hdet
  have hl:(T*V) (Fin.last N) 0=1:=by
    rw [hTV];simp [V,vandermonde_apply]
  rw [hl,mul_one,Fin.succAbove_last,Fin.succAbove_zero] at hdet
  have zQr:(T*V).submatrix Fin.castSucc Fin.succ=
      Matrix.of fun (i k:Fin N)=>lam i.castSucc^((k:ℕ)+1)-lam i.succ^((k:ℕ)+1):=by
    ext i k
    rw [submatrix_apply,hTV]
    have h:((i.castSucc:Fin (N+1)):ℕ)+1<N+1:=by simp
    rw [dif_pos h]
    simp only [V,vandermonde_apply,Fin.val_succ,of_apply]
    congr 2
  rw [zQr] at hdet
  rw [←hdet,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
end OMA.Weyl
end
section
open Finset Matrix MeasureTheory
open scoped ENNReal Nat
namespace OMA.Weyl
variable {N:ℕ}
lemma zQ8q (lam:Fin (N+1)->ℝ) (f:Fin N->ℝ->ℝ):
 ∫ μ in Box lam,∏ i,f i (μ i)=∏ i,∫ x in Set.Ioo (lam i.succ) (lam i.castSucc),f i x:=by
 rw [Box,volume_pi,Measure.restrict_pi_pi]
 exact integral_fintype_prod_eq_prod f
lemma zQ9r {a b:ℝ} (hab:a<=b) (k:ℕ):
 ∫ x in Set.Ioo a b,x^k=(b^(k+1)-a^(k+1))/(k+1):=by
 rw [←integral_Ioc_eq_integral_Ioo,<-intervalIntegral.integral_of_le hab,integral_pow]
lemma zQ7n (lam:Fin (N+1)->ℝ):
 Box lam⊆Set.univ.pi fun l=>Set.Icc (lam l.succ) (lam l.castSucc):=
 Set.pi_mono fun _ _=>Set.Ioo_subset_Icc_self
lemma zQ17 {f:(Fin N->ℝ)->ℝ} (hf:Continuous f) (lam:Fin (N+1)->ℝ):
 IntegrableOn f (Box lam):=
 (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _=>isCompact_Icc)).mono_set
  (zQ7n lam)
lemma zQ9s {lam:Fin (N+1)->ℝ} (hlam:StrictAnti lam):
    ∫ μ in Box lam,vdm μ=(Matrix.of fun (i k:Fin N)=>
      (lam i.castSucc^((k:ℕ)+1)-lam i.succ^((k:ℕ)+1))/((k:ℕ)+1)).det:=by
  have e:∀ μ:Fin N->ℝ,vdm μ=∑ σ:Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ:ℤ):ℝ)*∏ i,μ i^((σ i:Fin N):ℕ):=by
    intro μ
    rw [←zQp,<-det_transpose,det_apply']
    simp [vandermonde_apply]
  simp_rw [e]
  rw [integral_finset_sum]
  · rw [←det_transpose,det_apply']
    refine sum_congr rfl fun σ _=>?_
    rw [integral_const_mul,zQ8q lam (fun i x=>x^((σ i:Fin N):ℕ))]
    congr 1
    refine prod_congr rfl fun i _=>?_
    rw [zQ9r (hlam (Fin.castSucc_lt_succ:i.castSucc< i.succ)).le,transpose_apply,of_apply]
  · intro σ _
    refine zQ17 ?_ lam
    exact continuous_const.mul (continuous_finset_prod _ fun i _=>(continuous_apply i).pow _)
lemma zQck (N:ℕ):∏ k:Fin N,(1/((k:ℕ)+1:ℝ))=1/(N !:ℝ):=by
 have h:∏ k∈range N,((k:ℝ)+1)=(N !:ℝ):=by
  rw [←Finset.prod_range_add_one_eq_factorial,Nat.cast_prod]
  push_cast;rfl
 rw [Fin.prod_univ_eq_prod_range (fun k=>1/((k:ℝ)+1)) N,prod_div_distrib,prod_const_one,h]
theorem DA {lam:Fin (N+1)->ℝ} (hlam:StrictAnti lam):
 ∫⁻ μ in Box lam,ENNReal.ofReal |vdm μ| =ENNReal.ofReal (|vdm lam| /N !):=by
 have hint:IntegrableOn (fun μ:Fin N->ℝ=> |vdm μ|) (Box lam):=by
  refine zQ17 ?_ lam
  unfold vdm
  exact (continuous_finset_prod _ fun i _=>continuous_finset_prod _ fun j _=>
   (continuous_apply j).sub (continuous_apply i)).abs
 rw [←ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _=>abs_nonneg _)]
 congr 1
 have zQ28:MeasurableSet (Box lam):=
  MeasurableSet.univ_pi fun _=>measurableSet_Ioo
 have h1:∫ μ in Box lam, |vdm μ| =zQ1y N*∫ μ in Box lam,vdm μ:=by
  rw [←integral_const_mul]
  exact setIntegral_congr_fun zQ28 fun μ hμ=>zQg8 (zQ60 hlam hμ)
 have hnn:0<=∫ μ in Box lam, |vdm μ| :=setIntegral_nonneg zQ28 fun _ _=>abs_nonneg _
 rw [←abs_of_nonneg hnn,h1,abs_mul,zQ9s hlam]
 have hv: |zQ1y N| =1:=by
  have:=zQdr N
  have h:=abs_mul_self (zQ1y N)
  nlinarith [abs_nonneg (zQ1y N),sq_abs (zQ1y N)]
 rw [hv,one_mul]
 have hc:(Matrix.of fun (i k:Fin N)=>
  (lam i.castSucc^((k:ℕ)+1)-lam i.succ^((k:ℕ)+1))/((k:ℕ)+1))=
  Matrix.of fun (i k:Fin N)=>(1/((k:ℕ)+1:ℝ))*
        (lam i.castSucc^((k:ℕ)+1)-lam i.succ^((k:ℕ)+1)):=by
  ext i k;simp only [of_apply];ring
 have hd:=det_mul_row (fun k:Fin N=>1/((k:ℕ)+1:ℝ))
  (Matrix.of fun (i k:Fin N)=>lam i.castSucc^((k:ℕ)+1)-lam i.succ^((k:ℕ)+1))
 simp only [of_apply] at hd
 rw [hc,hd,abs_mul,zQew,zQck]
 rw [abs_of_pos (by positivity)]
 ring
end OMA.Weyl
end
section
open Finset Matrix MeasureTheory Function Set
open scoped ENNReal
namespace OMA.Weyl
variable {N:ℕ}
def Ord (m:ℕ):Set (Fin m->ℝ):={v | StrictAnti v}
lemma zQ2t (m:ℕ):IsOpen (Ord m):=by
 have:Ord m=⋂ i:Fin m,⋂ j:Fin m,{v:Fin m->ℝ | i<j->v j<v i}:=by
  ext v;simp only [Ord,mem_setOf_eq,mem_iInter];exact Iff.rfl
 rw [this]
 refine isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>?_
 by_cases h:i<j
 · simp only [h,true_implies];exact isOpen_lt (continuous_apply _) (continuous_apply _)
 · simp only [h,false_implies,setOf_true];exact isOpen_univ
def Ebig (N:ℕ):Set ((Fin N->ℝ)×(Fin (N+1)->ℝ)):=
 {p | ∀ l:Fin N,p.2 l.succ<p.1 l∧p.1 l<p.2 l.castSucc}
lemma zQex (N:ℕ):IsOpen (Ebig N):=by
 have:Ebig N=⋂ l:Fin N,({p:(Fin N->ℝ)×(Fin (N+1)->ℝ) | p.2 l.succ<p.1 l}∩
      {p | p.1 l<p.2 l.castSucc}):=by
  ext p;simp [Ebig]
 rw [this]
 refine isOpen_iInter_of_finite fun l=>?_
 exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
lemma zQ2m {μ:Fin N->ℝ} {lam:Fin (N+1)->ℝ}:(μ,lam)∈Ebig N↔lam∈zQx μ:=by
 simp only [Ebig,zQx,mem_setOf_eq]
 exact forall_congr' fun l=>And.comm
lemma zQ36 {μ:Fin N->ℝ} {lam:Fin (N+1)->ℝ}:(μ,lam)∈Ebig N↔μ∈Box lam:=by
 rw [zQfl];rfl
lemma zQds {μ:Fin N->ℝ} {lam:Fin (N+1)->ℝ} (h:(μ,lam)∈Ebig N):
 μ∈Ord N∧lam∈Ord (N+1):=by
 have hl:StrictAnti lam:=zQ19 (zQ2m.mp h)
 exact ⟨zQ60 hl (zQ36.mp h),hl⟩
theorem zQg9 (F:(Fin N->ℝ)->(Fin (N+1)->ℝ)->ℝ≥0∞) (hF:Measurable (uncurry F)):
    ∫⁻ μ in Ord N,∫⁻ lam in zQx μ,F μ lam=∫⁻ lam in Ord (N+1),∫⁻ μ in Box lam,F μ lam:=by
  set G:(Fin N->ℝ)->(Fin (N+1)->ℝ)->ℝ≥0∞:=fun μ lam=>(Ebig N).indicator (uncurry F) (μ,lam)
  have hG:Measurable (uncurry G):=hF.indicator (zQex N).measurableSet
  have h1:∫⁻ μ in Ord N,∫⁻ lam in zQx μ,F μ lam=∫⁻ μ,∫⁻ lam,G μ lam:=by
    rw [←lintegral_indicator (zQ2t N).measurableSet]
    congr 1;funext μ
    by_cases hμ:μ∈Ord N
    · rw [indicator_of_mem hμ,<-lintegral_indicator (zQ51 μ).measurableSet]
      congr 1;funext lam
      simp only [G,Set.indicator,uncurry_apply_pair]
      by_cases hl:lam∈zQx μ
      · rw [if_pos hl,if_pos (zQ2m.mpr hl)]
      · rw [if_neg hl,if_neg (fun h=>hl (zQ2m.mp h))]
    · rw [indicator_of_notMem hμ]
      have:∀ lam,G μ lam=0:=fun lam=>
        indicator_of_notMem (fun h=>hμ (zQds h).1) _
      simp [this]
  have h2:∫⁻ lam in Ord (N+1),∫⁻ μ in Box lam,F μ lam=∫⁻ lam,∫⁻ μ,G μ lam:=by
    rw [←lintegral_indicator (zQ2t (N+1)).measurableSet]
    congr 1;funext lam
    by_cases hl:lam∈Ord (N+1)
    · have hB:MeasurableSet (Box lam):=MeasurableSet.univ_pi fun _=>measurableSet_Ioo
      rw [indicator_of_mem hl,<-lintegral_indicator hB]
      congr 1;funext μ
      simp only [G,Set.indicator,uncurry_apply_pair]
      by_cases hm:μ∈Box lam
      · rw [if_pos hm,if_pos (zQ36.mpr hm)]
      · rw [if_neg hm,if_neg (fun h=>hm (zQ36.mp h))]
    · rw [indicator_of_notMem hl]
      have:∀ μ,G μ lam=0:=fun μ=>
        indicator_of_notMem (fun h=>hl (zQds h).2) _
      simp [this]
  rw [h1,h2]
  exact lintegral_lintegral_swap hG.aemeasurable
end OMA.Weyl
end
section
open Finset Matrix MeasureTheory Function Set
open scoped ENNReal ComplexConjugate
namespace OMA.Weyl
variable {N:ℕ}
def zQ0 {n:ℕ} (A:Fin n->Fin n->ℝ):Matrix (Fin n) (Fin n) ℂ:=
 fun i j=>
    if i=j then (A i i:ℂ)
    else if i<j then (A i j:ℂ)+(A j i:ℂ)*Complex.I
    else (A j i:ℂ)-(A i j:ℂ)*Complex.I
def zQt (a:ℝ) (b:Fin N->ℂ) (M:Matrix (Fin N) (Fin N) ℂ):
    Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=
 Matrix.of fun i j=>Fin.cases (Fin.cases (a:ℂ) (fun l=>star (b l)) j)
    (fun k=>Fin.cases (b k) (fun l=>M k l) j) i
lemma zQ5f (a:ℝ) (c:Fin N->ℂ) (μ:Fin N->ℝ):
 arrow a c μ=zQt a c (diagonal fun k=>(μ k:ℂ)):=by
 ext i j
 induction i using Fin.cases<;>induction j using Fin.cases<;>simp [arrow,zQt,diagonal_apply]
def subA (A:Fin (N+1)->Fin (N+1)->ℝ):Fin N->Fin N->ℝ:=fun i j=>A i.succ j.succ
noncomputable def bvec (A:Fin (N+1)->Fin (N+1)->ℝ):Fin N->ℂ:=
 fun l=>(A 0 l.succ:ℂ)-(A l.succ 0:ℂ)*Complex.I
lemma zQdt (A:Fin (N+1)->Fin (N+1)->ℝ):
    zQ0 A=zQt (A 0 0) (bvec A) (zQ0 (subA A)):=by
  ext i j
  induction i using Fin.cases with
  | zero=>
    induction j using Fin.cases with
    | zero=>simp [zQ0,zQt]
    | succ l=>
      simp only [zQ0,zQt,bvec,of_apply,Fin.cases_zero,Fin.cases_succ,
        (Fin.succ_ne_zero l).symm,if_false,Fin.succ_pos,if_true]
      simp [Complex.ext_iff]
  | succ k=>
    induction j using Fin.cases with
    | zero=>
      simp only [zQ0,zQt,bvec,of_apply,Fin.cases_zero,Fin.cases_succ,Fin.succ_ne_zero,
        if_false,not_lt_zero',Fin.not_lt_zero]
    | succ l=>
      simp only [zQ0,zQt,subA,of_apply,Fin.cases_succ,Fin.succ_inj,Fin.succ_lt_succ_iff]
def zQ5g (U:Matrix (Fin N) (Fin N) ℂ):Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=
 zQt 1 0 U
lemma zQ52 (U:Matrix (Fin N) (Fin N) ℂ) (a:ℝ) (b:Fin N->ℂ)
 (M:Matrix (Fin N) (Fin N) ℂ):
 zQ5g U*zQt a b M*star (zQ5g U)=zQt a (U*ᵥ b) (U*M*star U):=by
 ext i j
 induction i using Fin.cases<;>induction j using Fin.cases<;>
  simp [zQ5g,zQt,mul_apply,Fin.sum_univ_succ,star_apply,mulVec,dotProduct,
      Finset.sum_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
lemma zQhp {U:Matrix (Fin N) (Fin N) ℂ} (hU:U∈unitaryGroup (Fin N) ℂ):
 zQ5g U∈unitaryGroup (Fin (N+1)) ℂ:=by
 rw [mem_unitaryGroup_iff]
 have h:=mem_unitaryGroup_iff.mp hU
 have e:=zQ52 U 1 0 1
 rw [Matrix.mul_one] at e
 have hz:∀ i:Fin N,(0:Fin (N+1))≠i.succ:=fun i=>(Fin.succ_ne_zero i).symm
 have h1:zQt (N:=N) 1 0 1=1:=by
  ext i j
  induction i using Fin.cases<;>induction j using Fin.cases<;>simp [zQt,one_apply,hz]
 have e2:zQ5g U*star (zQ5g U)=zQt 1 (U*ᵥ 0) (U*star U):=by
  rw [←e,h1,Matrix.mul_one]
 rw [e2,mulVec_zero,h,h1]
lemma zQ8r {E:Type*} {ψ:Matrix (Fin (N+1)) (Fin (N+1)) ℂ->E} (hψ:zQ2s ψ)
    (a:ℝ) (c:Fin N->ℂ) (μ:Fin N->ℝ):
    ψ (arrow a c μ)=ψ (arrow a (fun l=>((‖c l‖ :ℝ):ℂ)) μ):=by
  set ph:Fin N->ℂ:=fun l=>if c l=0 then 1 else c l/((‖c l‖ :ℝ):ℂ)
  have hph:∀ l,ph l*((‖c l‖ :ℝ):ℂ)=c l:=by
    intro l
    simp only [ph]
    split_ifs with h
    · simp [h]
    · have:((‖c l‖ :ℝ):ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr h
      field_simp
  have hph1:∀ l,star (ph l)*ph l=1:=by
    intro l
    have e:star (ph l)*ph l=((Complex.normSq (ph l):ℝ):ℂ):=by
      rw [Complex.normSq_eq_conj_mul_self,Complex.star_def]
    rw [e]
    have:Complex.normSq (ph l)=1:=by
      simp only [ph]
      split_ifs with h
      · simp
      · have hn: ‖c l‖ ≠0:=norm_ne_zero_iff.mpr h
        rw [Complex.normSq_div,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq]
        field_simp
    rw [this,Complex.ofReal_one]
  set D:Matrix (Fin (N+1)) (Fin (N+1)) ℂ:=diagonal (Fin.cons 1 ph)
  have hD:D∈unitaryGroup (Fin (N+1)) ℂ:=by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
       <-diagonal_one]
    congr 1;funext i
    induction i using Fin.cases with
    | zero=>simp
    | succ l=>simp only [Fin.cons_succ,Pi.star_apply];rw [mul_comm];exact hph1 l
  rw [←hψ D hD (arrow a (fun l=>((‖c l‖ :ℝ):ℂ)) μ)]
  congr 1
  ext i j
  rw [star_eq_conjTranspose,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  induction i using Fin.cases with
  | zero=>
    induction j using Fin.cases with
    | zero=>simp [arrow]
    | succ l=>
      simp only [arrow,of_apply,Fin.cases_zero,Fin.cases_succ,Fin.cons_zero,Fin.cons_succ,
        Pi.star_apply,one_mul]
      have h3:c l=ph l*((‖c l‖ :ℝ):ℂ):=(hph l).symm
      set r:ℂ:=((‖c l‖ :ℝ):ℂ) with hr
      have hrs:star r=r:=by rw [hr,Complex.star_def,Complex.conj_ofReal]
      rw [h3,star_mul',hrs]
      ring
  | succ k=>
    induction j using Fin.cases with
    | zero=>
      simp only [arrow,of_apply,Fin.cases_zero,Fin.cases_succ,Fin.cons_zero,Fin.cons_succ,
        Pi.star_apply,star_one,mul_one]
      exact (hph k).symm
    | succ l=>
      simp only [arrow,of_apply,Fin.cases_succ,Fin.cons_succ,Pi.star_apply]
      by_cases h:k=l
      · subst h;simp only [if_true]
        rw [mul_comm (ph k),mul_assoc,<-mul_assoc,mul_comm _ (ph k)]
        rw [show ph k*(μ k:ℂ)*star (ph k)=(μ k:ℂ)*(star (ph k)*ph k) by ring,hph1,mul_one]
      · simp [h]
def zQ3k (N:ℕ):Set (Fin N->ℂ):={b | ∑ l,Complex.normSq (b l)<1}
lemma zQ8s {U:Matrix (Fin N) (Fin N) ℂ} (hU:U∈unitaryGroup (Fin N) ℂ)
    (b:Fin N->ℂ):∑ l,Complex.normSq ((U*ᵥ b) l)=∑ l,Complex.normSq (b l):=by
  have key:∀ v:Fin N->ℂ,((∑ l,Complex.normSq (v l):ℝ):ℂ)=star v⬝ᵥ v:=by
    intro v
    simp only [dotProduct,Pi.star_apply,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,
      Complex.star_def]
  have h2:star (U*ᵥ b)⬝ᵥ (U*ᵥ b)=star b⬝ᵥ b:=by
    rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,<-star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp hU,vecMul_one]
  exact_mod_cast (key (U*ᵥ b)).trans (h2.trans (key b).symm)
end OMA.Weyl
end
section
open Finset Matrix MeasureTheory Function Set
open scoped ENNReal NNReal
namespace OMA.Weyl
variable {N:ℕ}
lemma zQ7q (N:ℕ):IsOpen (zQ3k N):=
 isOpen_lt (continuous_finset_sum _ fun l _=>Complex.continuous_normSq.comp (continuous_apply l))
  continuous_const
lemma zQdu (N:ℕ):zQ3k N⊆Metric.closedBall (0:Fin N->ℂ) 1:=by
 intro b hb
 rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
 intro l
 have h1:Complex.normSq (b l)<=∑ l,Complex.normSq (b l):=
  single_le_sum (fun l _=>Complex.normSq_nonneg (b l)) (mem_univ l)
 have h2: ‖b l‖ ^2<=1:=by rw [←Complex.normSq_eq_norm_sq];exact le_trans h1 (le_of_lt hb)
 nlinarith [norm_nonneg (b l)]
noncomputable def zQ45 {U:Matrix (Fin N) (Fin N) ℂ} (hU:U∈unitaryGroup (Fin N) ℂ):
 (Fin N->ℂ)≃L[ℝ] (Fin N->ℂ):=
 LinearEquiv.toContinuousLinearEquiv
  { toFun:=fun b=>U*ᵥ b
    invFun:=fun b=>star U*ᵥ b
    map_add':=fun b c=>mulVec_add U b c
    map_smul':=fun r b=>by
     simp only [RingHom.id_apply]
     rw [show r•b=(r:ℂ)•b from rfl,mulVec_smul];rfl
    left_inv:=fun b=>by
     simp only [mulVec_mulVec,mem_unitaryGroup_iff'.mp hU,one_mulVec]
    right_inv:=fun b=>by
     simp only [mulVec_mulVec,mem_unitaryGroup_iff.mp hU,one_mulVec]}
lemma zQdv {U:Matrix (Fin N) (Fin N) ℂ} (hU:U∈unitaryGroup (Fin N) ℂ) (b:Fin N->ℂ):
 zQ45 hU b=U*ᵥ b:=rfl
theorem zQ7r {U:Matrix (Fin N) (Fin N) ℂ} (hU:U∈unitaryGroup (Fin N) ℂ):
 Measure.map (fun b:Fin N->ℂ=>U*ᵥ b) volume=volume:=by
 have hT:(fun b:Fin N->ℂ=>U*ᵥ b)=zQ45 hU:=rfl
 rw [hT]
 have:=Measure.isAddLeftInvariant_eq_smul (Measure.map (zQ45 hU) volume) (volume:Measure (Fin N->ℂ))
 set c:=Measure.addHaarScalarFactor (Measure.map (zQ45 hU) volume) (volume:Measure (Fin N->ℂ))
 have hB:MeasurableSet (zQ3k N):=(zQ7q N).measurableSet
 have hpre:(zQ45 hU) ⁻¹' zQ3k N=zQ3k N:=by
  ext b;simp only [Set.mem_preimage,zQ3k,Set.mem_setOf_eq,zQdv,zQ8s hU]
 have h1:Measure.map (zQ45 hU) volume (zQ3k N)=volume (zQ3k N):=by
  rw [Measure.map_apply (zQ45 hU).continuous.measurable hB,hpre]
 have hpos:volume (zQ3k N)≠0:=
  (zQ7q N).measure_ne_zero volume ⟨0,by simp [zQ3k]⟩
 have hfin:volume (zQ3k N)≠⊤:=
  ((Metric.isBounded_closedBall).subset (zQdu N)).measure_lt_top.ne
 rw [this,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul] at h1
 have hc:((c:ℝ≥0∞))=1:=by
  have:=(ENNReal.mul_left_inj hpos hfin).mp (h1.trans (one_mul _).symm)
  exact this
 rw [this,show (c:ℝ≥0)=1 from by exact_mod_cast hc,one_smul]
theorem zQ9t (g:ℝ->ℝ≥0∞) (hg:Measurable g):
 ∫⁻ c:ℂ,g (‖c‖ ^2)=ENNReal.ofReal Real.pi*∫⁻ q in Ioi (0:ℝ),g q:=by
 rw [←Complex.lintegral_comp_polarCoord_symm]
 have zQ3w:polarCoord.target=Ioi (0:ℝ)×ˢ Ioo (-Real.pi) Real.pi:=rfl
 rw [zQ3w]
 have e:∀ p:ℝ×ℝ,p∈Ioi (0:ℝ)×ˢ Ioo (-Real.pi) Real.pi->
  ENNReal.ofReal p.1•g (‖Complex.polarCoord.symm p‖ ^2)=ENNReal.ofReal p.1*g (p.1^2):=by
  rintro ⟨r,θ⟩ ⟨hr,_⟩
  simp only [smul_eq_mul,Complex.polarCoord_symm_apply]
  congr 2
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  have: ‖(Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I‖ =1:=by
   rw [Complex.ofReal_cos,Complex.ofReal_sin];exact Complex.norm_cos_add_sin_mul_I θ
  rw [this,mul_one]
 rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) e]
 rw [show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod volume from rfl,
    <-Measure.prod_restrict,lintegral_prod _ (by fun_prop)]
 simp only [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
 rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
 have hinj:InjOn (fun r:ℝ=>r^2) (Set.Ioi (0:ℝ)):=by
  intro r hr r' hr' h
  have:=Set.mem_Ioi.mp hr;have:=Set.mem_Ioi.mp hr'
  simp only at h
  nlinarith [sq_nonneg (r-r'),sq_nonneg (r+r')]
 have zQr:=lintegral_image_eq_lintegral_abs_deriv_mul (f:=fun r:ℝ=>r^2)
  (f':=fun r=>2*r) measurableSet_Ioi
  (fun r _=>(hasDerivAt_pow 2 r).hasDerivWithinAt.congr_deriv (by norm_num)) hinj g
 have himg:(fun r:ℝ=>r^2) '' Set.Ioi 0=Set.Ioi (0:ℝ):=by
  ext q;simp only [Set.mem_image,Set.mem_Ioi]
  constructor
  · rintro ⟨r,hr,rfl⟩;positivity
  · intro hq;exact ⟨Real.sqrt q,Real.sqrt_pos.mpr hq,Real.sq_sqrt hq.le⟩
 rw [himg] at zQr
 rw [zQr]
 have e2:∀ r∈Set.Ioi (0:ℝ),ENNReal.ofReal |2*r| *g (r^2)=
  ENNReal.ofReal 2*(ENNReal.ofReal r*g (r^2)):=by
  intro r hr
  rw [abs_of_pos (by have:=Set.mem_Ioi.mp hr;linarith),ENNReal.ofReal_mul (by norm_num),mul_assoc]
 rw [setLIntegral_congr_fun measurableSet_Ioi e2,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
  show Real.pi- -Real.pi=2*Real.pi by ring,ENNReal.ofReal_mul (by norm_num:(0:ℝ)<=2)]
 ring
theorem zQ8t:
    Measure.map (fun c:ℂ=> ‖c‖ ^2) volume=ENNReal.ofReal Real.pi•volume.restrict (Ioi (0:ℝ)):=by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,Measure.smul_apply,smul_eq_mul]
  rw [←lintegral_indicator_one (measurableSet_preimage (by fun_prop) hs)]
  have e1:((fun c:ℂ=> ‖c‖ ^2) ⁻¹' s).indicator (1:ℂ->ℝ≥0∞)=
      fun c=>s.indicator (1:ℝ->ℝ≥0∞) (‖c‖ ^2):=by
    funext c
    by_cases hc: ‖c‖ ^2∈s
    · rw [Set.indicator_of_mem (show c∈(fun c:ℂ=> ‖c‖ ^2) ⁻¹' s from hc),Set.indicator_of_mem hc]
      rfl
    · rw [Set.indicator_of_notMem (show c∉(fun c:ℂ=> ‖c‖ ^2) ⁻¹' s from hc),
        Set.indicator_of_notMem hc]
  rw [e1,zQ9t _ (measurable_one.indicator hs),lintegral_indicator_one hs]
theorem zQ8u:
    Measure.map (fun (c:Fin N->ℂ) (l:Fin N)=> ‖c l‖ ^2) volume=
      ENNReal.ofReal Real.pi^N•volume.restrict (Set.univ.pi fun _:Fin N=>Ioi (0:ℝ)):=by
  have hF:Measurable (fun (c:Fin N->ℂ) (l:Fin N)=> ‖c l‖ ^2):=by fun_prop
  have hπ0:ENNReal.ofReal Real.pi^N≠0:=pow_ne_zero _ (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  have hπt:ENNReal.ofReal Real.pi^N≠⊤:=ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have key:Measure.pi (fun _:Fin N=>volume.restrict (Ioi (0:ℝ)))=
      (ENNReal.ofReal Real.pi^N)⁻¹•Measure.map (fun (c:Fin N->ℂ) (l:Fin N)=> ‖c l‖ ^2) volume:=by
    refine Measure.pi_eq fun t ht=>?_
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hF (MeasurableSet.univ_pi ht)]
    have hpre:(fun (c:Fin N->ℂ) (l:Fin N)=> ‖c l‖ ^2) ⁻¹' Set.univ.pi t=
        Set.univ.pi fun l=>(fun c:ℂ=> ‖c‖ ^2) ⁻¹' t l:=by
      ext c;simp
    rw [hpre,volume_pi,Measure.pi_pi]
    have h1:∀ l,(volume:Measure ℂ) ((fun c:ℂ=> ‖c‖ ^2) ⁻¹' t l)=
        ENNReal.ofReal Real.pi*volume.restrict (Ioi (0:ℝ)) (t l):=by
      intro l
      rw [←Measure.map_apply (by fun_prop) (ht l),zQ8t,Measure.smul_apply,smul_eq_mul]
    simp_rw [h1]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,<-mul_assoc,
      ENNReal.inv_mul_cancel hπ0 hπt,one_mul]
  conv_rhs=>rw [volume_pi,Measure.restrict_pi_pi]
  rw [key,smul_smul,ENNReal.mul_inv_cancel hπ0 hπt,one_smul]
theorem zQ9u (G:(Fin N->ℝ)->ℝ≥0∞) (hG:Measurable G):
 ∫⁻ c:Fin N->ℂ,G (fun l=> ‖c l‖ ^2)=
  ENNReal.ofReal Real.pi^N*∫⁻ q in Set.univ.pi (fun _:Fin N=>Ioi (0:ℝ)),G q:=by
 have hF:Measurable (fun (c:Fin N->ℂ) (l:Fin N)=> ‖c l‖ ^2):=by fun_prop
 rw [←lintegral_map hG hF,zQ8u,lintegral_smul_measure,smul_eq_mul]
end OMA.Weyl
end
section
open Finset Matrix MeasureTheory Function Set
open scoped ENNReal NNReal
namespace OMA.Weyl
variable {N:ℕ}
noncomputable instance instMeasurableSpaceMatrixC (n:ℕ):MeasurableSpace (Matrix (Fin n) (Fin n) ℂ):=
 borel _
instance instBorelSpaceMatrixC (n:ℕ):BorelSpace (Matrix (Fin n) (Fin n) ℂ):=⟨rfl⟩
instance instSecondCountableMatrixC (n:ℕ):SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ):=
 inferInstanceAs (SecondCountableTopology (Fin n->Fin n->ℂ))
lemma zQ8v (n:ℕ):Continuous (zQ0 (n:=n)):=by
 refine continuous_pi fun i=>continuous_pi fun j=>?_
 unfold zQ0
 split_ifs<;>fun_prop
lemma zQ1z:
 Continuous fun q:(ℝ×(Fin N->ℂ))×Matrix (Fin N) (Fin N) ℂ=>zQt q.1.1 q.1.2 q.2:=by
 refine continuous_pi fun i=>continuous_pi fun j=>?_
 induction i using Fin.cases<;>induction j using Fin.cases<;>simp only [zQt,of_apply,
  Fin.cases_zero,Fin.cases_succ]<;>fun_prop
noncomputable def Iin (ψ:Matrix (Fin (N+1)) (Fin (N+1)) ℂ->ℝ≥0∞) (M:Matrix (Fin N) (Fin N) ℂ):
 ℝ≥0∞:=
 ∫⁻ x:ℝ×(Fin N->ℂ),ψ (zQt x.1 x.2 M)
lemma zQbj {ψ:Matrix (Fin (N+1)) (Fin (N+1)) ℂ->ℝ≥0∞} (hψ:Measurable ψ):
 Measurable (Iin ψ):=by
 have:Measurable fun p:Matrix (Fin N) (Fin N) ℂ×(ℝ×(Fin N->ℂ))=>ψ (zQt p.2.1 p.2.2 p.1):=
  hψ.comp (zQ1z.comp (continuous_snd.prodMk continuous_fst)).measurable
 exact this.lintegral_prod_right'
lemma zQey {U:Matrix (Fin N) (Fin N) ℂ} (hU:U∈unitaryGroup (Fin N) ℂ) (a:ℝ)
 (b:Fin N->ℂ) (M:Matrix (Fin N) (Fin N) ℂ):
 zQt a b (U*M*star U)=zQ5g U*zQt a (star U*ᵥ b) M*star (zQ5g U):=by
 rw [zQ52,mulVec_mulVec,mem_unitaryGroup_iff.mp hU,one_mulVec]
lemma zQez {ψ:Matrix (Fin (N+1)) (Fin (N+1)) ℂ->ℝ≥0∞} (hψm:Measurable ψ)
    (hψ:zQ2s ψ):zQ2s (Iin ψ):=by
  intro U hU M
  unfold Iin
  have hsU:star U∈unitaryGroup (Fin N) ℂ:=Unitary.star_mem hU
  have hmp:MeasurePreserving (Prod.map (id:ℝ->ℝ) (fun b:Fin N->ℂ=>star U*ᵥ b))
      (volume.prod volume) (volume.prod volume):=
    (MeasurePreserving.id volume).prod
      ⟨(zQ45 hsU).continuous.measurable,zQ7r hsU⟩
  simp_rw [zQey hU,hψ _ (zQhp hU)]
  rw [show (volume:Measure (ℝ×(Fin N->ℂ)))=(volume:Measure ℝ).prod volume from rfl]
  have hg:Measurable fun x:ℝ×(Fin N->ℂ)=>ψ (zQt x.1 x.2 M):=
    hψm.comp (zQ1z.comp (continuous_id.prodMk continuous_const)).measurable
  exact hmp.lintegral_comp hg
lemma zQbk (g:(Fin (N+1)->ℝ)->ℝ≥0∞) (hg:Measurable g):
    ∫⁻ x in zQy N,g x=
      ∫⁻ a:ℝ,∫⁻ q in Set.univ.pi (fun _:Fin N=>Ioi (0:ℝ)),g (Fin.cons a q):=by
  have hmp:=measurePreserving_piFinSuccAbove (fun _:Fin (N+1)=>(volume:Measure ℝ)) 0
  have hS:MeasurableSet (zQy N):=(zQ97 N).measurableSet
  rw [←lintegral_indicator hS,<-volume_pi.symm.trans rfl]
  rw [←hmp.symm.lintegral_comp (hg.indicator hS)]
  rw [show (volume:Measure ℝ).prod (Measure.pi fun _:Fin N=>(volume:Measure ℝ))=
    (volume:Measure ℝ).prod (volume:Measure (Fin N->ℝ)) from rfl]
  rw [lintegral_prod]
  swap
  · exact ((hg.indicator hS).comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable).aemeasurable
  congr 1;funext a
  rw [←lintegral_indicator (MeasurableSet.univ_pi fun _=>measurableSet_Ioi)]
  congr 1;funext q
  have e:(MeasurableEquiv.piFinSuccAbove (fun _:Fin (N+1)=>ℝ) 0).symm (a,q)=Fin.cons a q:=by
    simp [MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv,Fin.insertNth_zero']
  rw [e]
  simp only [Set.indicator,zQy,Set.mem_setOf_eq,Fin.cons_succ,Set.mem_pi,Set.mem_univ,Set.mem_Ioi,
    true_implies]
lemma zQ9v (μ:Fin N->ℝ):Continuous fun p:ℝ×(Fin N->ℂ)=>arrow p.1 p.2 μ:=by
 simp_rw [zQ5f]
 exact zQ1z.comp (continuous_id.prodMk continuous_const)
lemma zQ26 {ψ:Matrix (Fin (N+1)) (Fin (N+1)) ℂ->ℝ≥0∞} (hψm:Measurable ψ)
 (μ:Fin N->ℝ) {X:Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
 (f:X->ℝ×(Fin N->ℂ)) (hf:Continuous f):
 Measurable fun x=>ψ (arrow (f x).1 (f x).2 μ):=
 hψm.comp ((zQ9v μ).comp hf).measurable
theorem zQiv {ψ:Matrix (Fin (N+1)) (Fin (N+1)) ℂ->ℝ≥0∞} (hψm:Measurable ψ)
    (hψ:zQ2s ψ) {μ:Fin N->ℝ} (hμ:StrictAnti μ):
    Iin ψ (diagonal fun k=>(μ k:ℂ))*ENNReal.ofReal (vdm μ^2)=
      ENNReal.ofReal Real.pi^N*
        ∫⁻ lam in zQx μ,ENNReal.ofReal |vdm μ| *
          (ENNReal.ofReal |vdm lam| *ψ (diagonal fun i=>(lam i:ℂ))):=by
  have h1 : Iin ψ (diagonal fun k=>(μ k:ℂ))=
      ENNReal.ofReal Real.pi^N*
        ∫⁻ x in zQy N,ψ (arrow (x 0) (fun l:Fin N=>(Real.sqrt (x l.succ):ℂ)) μ):=by
    unfold Iin
    simp_rw [←zQ5f]
    rw [lintegral_congr fun x:ℝ×(Fin N->ℂ)=>zQ8r hψ x.1 x.2 μ]
    rw [show (volume:Measure (ℝ×(Fin N->ℂ)))=(volume:Measure ℝ).prod volume from rfl,
      lintegral_prod]
    swap
    · exact (zQ26 hψm μ
        (fun x:ℝ×(Fin N->ℂ)=>(x.1,fun l=>((‖x.2 l‖ :ℝ):ℂ))) (by fun_prop)).aemeasurable
    have h2 :∀ a:ℝ,∫⁻ b:Fin N->ℂ,ψ (arrow a (fun l=>((‖b l‖ :ℝ):ℂ)) μ)=
        ENNReal.ofReal Real.pi^N*
          ∫⁻ q in Set.univ.pi (fun _:Fin N=>Ioi (0:ℝ)),
            ψ (arrow a (fun l:Fin N=>(Real.sqrt (q l):ℂ)) μ):=by
      intro a
      rw [←zQ9u (fun q:Fin N->ℝ=>ψ (arrow a (fun l:Fin N=>(Real.sqrt (q l):ℂ)) μ))
        (zQ26 hψm μ
          (fun q:Fin N->ℝ=>(a,fun l=>((Real.sqrt (q l):ℝ):ℂ))) (by fun_prop))]
      congr 1;funext b
      congr 2;funext l
      rw [Real.sqrt_sq (norm_nonneg _)]
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      zQbk (fun x:Fin (N+1)->ℝ=>
          ψ (arrow (x 0) (fun l:Fin N=>(Real.sqrt (x l.succ):ℂ)) μ))
        (zQ26 hψm μ
          (fun x:Fin (N+1)->ℝ=>(x 0,fun l=>((Real.sqrt (x l.succ):ℝ):ℂ))) (by fun_prop))]
    simp only [Fin.cons_zero,Fin.cons_succ]
  rw [h1]
  have hfix:=zQiu hμ ψ hψ
  have hsq:ENNReal.ofReal (vdm μ^2)=ENNReal.ofReal |vdm μ| *ENNReal.ofReal |vdm μ| :=by
    rw [←ENNReal.ofReal_mul (abs_nonneg _),<-sq,sq_abs]
  rw [hsq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,<-hfix]
  ring
end OMA.Weyl
end
section
open Finset Matrix MeasureTheory Function Set
open scoped ENNReal NNReal Nat
namespace OMA.Weyl
def zQ3z (N:ℕ):Prop:=
  ∃ c :ℝ≥0∞,c≠0∧c≠⊤∧∀ ψ:Matrix (Fin N) (Fin N) ℂ->ℝ≥0∞,Measurable ψ->zQ2s ψ->
    ∫⁻ A:Fin N->Fin N->ℝ,ψ (zQ0 A)=
      c*∫⁻ lam in Ord N,ψ (diagonal fun i=>(lam i:ℂ))*ENNReal.ofReal (vdm lam^2)
theorem zQ9w:zQ3z 0:=by
 refine ⟨1,one_ne_zero,ENNReal.one_ne_top,fun ψ _ _=>?_⟩
 have hO:Ord 0=univ:=by
  ext v;simp only [Ord,Set.mem_setOf_eq,Set.mem_univ,iff_true];intro i;exact i.elim0
 rw [hO,Measure.restrict_univ,one_mul,lintegral_unique,lintegral_unique]
 have hv:∀ v:Fin 0->ℝ,vdm v=1:=fun v=>by simp [vdm]
 rw [hv,one_pow,ENNReal.ofReal_one,mul_one]
 congr 1
 · congr 1
   ext i;exact i.elim0
 · simp [volume_pi,Measure.pi_of_empty]
noncomputable def zQgb (N:ℕ):
 (Fin (N+1)->Fin (N+1)->ℝ)≃ₗ[ℝ] ((ℝ×(Fin N->ℂ))×(Fin N->Fin N->ℝ)) where
 toFun A:=((A 0 0,bvec A),subA A)
 invFun p:=fun i j=>Fin.cases (Fin.cases p.1.1 (fun l=>(p.1.2 l).re) j)
  (fun k=>Fin.cases (-(p.1.2 k).im) (fun l=>p.2 k l) j) i
 map_add' A B:=by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext l;simp only [bvec,Pi.add_apply,Prod.snd_add,Prod.fst_add];push_cast;ring
 map_smul' r A:=by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext l
  simp only [bvec,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Prod.smul_snd,Prod.smul_fst,
   Complex.real_smul]
  push_cast;ring
 left_inv A:=by
  funext i j
  induction i using Fin.cases<;>induction j using Fin.cases<;>simp [bvec,subA]
 right_inv p:=by
  obtain ⟨⟨a,b⟩,A'⟩:=p
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext l
  simp [bvec,Complex.ext_iff]
theorem zQ9x (N:ℕ) (ih:zQ3z N):zQ3z (N+1):=by
  obtain ⟨c,hc0,hct,hc⟩:=ih
  set T:=(zQgb N).toContinuousLinearEquiv with zQq2
  haveI hH1:(volume:Measure (ℝ×(Fin N->ℂ))).IsAddHaarMeasure:=
    Measure.prod.instIsAddHaarMeasure (volume:Measure ℝ) (volume:Measure (Fin N->ℂ))
  haveI hH2:(volume:Measure (Fin N->Fin N->ℝ)).IsAddHaarMeasure:=
    Measure.pi.isAddHaarMeasure (fun _:Fin N=>(volume:Measure (Fin N->ℝ)))
  haveI hH0:(volume:Measure (Fin (N+1)->Fin (N+1)->ℝ)).IsAddHaarMeasure:=
    Measure.pi.isAddHaarMeasure (fun _:Fin (N+1)=>(volume:Measure (Fin (N+1)->ℝ)))
  haveI hH:(volume:Measure ((ℝ×(Fin N->ℂ))×(Fin N->Fin N->ℝ))).IsAddHaarMeasure:=
    Measure.prod.instIsAddHaarMeasure (volume:Measure (ℝ×(Fin N->ℂ)))
      (volume:Measure (Fin N->Fin N->ℝ))
  haveI hHT:(Measure.map T volume).IsAddHaarMeasure:=T.isAddHaarMeasure_map volume
  obtain ⟨κ,hmap⟩:∃ κ:ℝ≥0,Measure.map T volume=
      κ•(volume:Measure ((ℝ×(Fin N->ℂ))×(Fin N->Fin N->ℝ))):=
    ⟨_,Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hκ:(κ:ℝ≥0∞)≠0:=by
    intro h
    have h0:κ=0:=by exact_mod_cast h
    have:Measure.map T volume=0:=by rw [hmap,h0,zero_smul]
    exact (Measure.map_ne_zero_iff T.continuous.measurable.aemeasurable).mpr
      (NeZero.ne volume) this
  set C:ℝ≥0∞:=(κ:ℝ≥0∞)*c*ENNReal.ofReal Real.pi^N*ENNReal.ofReal (1/(N !:ℝ))
  have zQnp:(0:ℝ)<1/(N !:ℝ):=by positivity
  refine ⟨C,?_,?_,fun ψ hψm hψ=>?_⟩
  · simp only [C,ne_eq,mul_eq_zero,not_or]
    exact ⟨⟨⟨hκ,hc0⟩,pow_ne_zero _ (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'⟩,
      (ENNReal.ofReal_pos.mpr zQnp).ne'⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hct)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ENNReal.ofReal_ne_top
  set Ψ:(ℝ×(Fin N->ℂ))×(Fin N->Fin N->ℝ)->ℝ≥0∞:=
    fun q=>ψ (zQt q.1.1 q.1.2 (zQ0 q.2)) with hΨ
  have hΨm:Measurable Ψ:=
    hψm.comp (zQ1z.comp (continuous_fst.prodMk
      ((zQ8v N).comp continuous_snd))).measurable
  have step1:∫⁻ A:Fin (N+1)->Fin (N+1)->ℝ,ψ (zQ0 A)=
      (κ:ℝ≥0∞)*∫⁻ A':Fin N->Fin N->ℝ,Iin ψ (zQ0 A'):=by
    have e1:∀ A,ψ (zQ0 A)=Ψ (T A):=by
      intro A;rw [zQdt];rfl
    simp_rw [e1]
    rw [←lintegral_map hΨm T.continuous.measurable,hmap,lintegral_smul_measure,ENNReal.smul_def,
      smul_eq_mul,show (volume:Measure ((ℝ×(Fin N->ℂ))×(Fin N->Fin N->ℝ)))=
        (volume:Measure (ℝ×(Fin N->ℂ))).prod volume from rfl,lintegral_prod_symm _ hΨm.aemeasurable]
    rfl
  have step2:=hc (Iin ψ) (zQbj hψm) (zQez hψm hψ)
  set F:(Fin N->ℝ)->(Fin (N+1)->ℝ)->ℝ≥0∞:=fun μ lam=>
    ENNReal.ofReal |vdm μ| *(ENNReal.ofReal |vdm lam| *ψ (diagonal fun i=>(lam i:ℂ))) with zQk2
  have step3:∫⁻ μ in Ord N,Iin ψ (diagonal fun k=>(μ k:ℂ))*ENNReal.ofReal (vdm μ^2)=
      ENNReal.ofReal Real.pi^N*∫⁻ μ in Ord N,∫⁻ lam in zQx μ,F μ lam:=by
    rw [←lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact setLIntegral_congr_fun (zQ2t N).measurableSet fun μ hμ=>zQiv hψm hψ hμ
  have hvdm:∀ m,Continuous (vdm (m:=m)):=fun m=>by
    unfold vdm
    exact continuous_finset_prod _ fun i _=>continuous_finset_prod _ fun j _=>
      (continuous_apply j).sub (continuous_apply i)
  have zQ42:Measurable fun lam:Fin (N+1)->ℝ=>ψ (diagonal fun i=>(lam i:ℂ)):=
    hψm.comp (Continuous.measurable (by fun_prop))
  have hFm:Measurable (uncurry F):=by
    simp only [zQk2]
    exact (ENNReal.measurable_ofReal.comp ((hvdm N).abs.measurable.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp ((hvdm (N+1)).abs.measurable.comp measurable_snd)).mul
        (zQ42.comp measurable_snd))
  have step4:=zQg9 F hFm
  have step5:∫⁻ lam in Ord (N+1),∫⁻ μ in Box lam,F μ lam=
      ENNReal.ofReal (1/(N !:ℝ))*
        ∫⁻ lam in Ord (N+1),ψ (diagonal fun i=>(lam i:ℂ))*ENNReal.ofReal (vdm lam^2):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (zQ2t (N+1)).measurableSet fun lam hl=>?_
    simp only [zQk2]
    have hm:Measurable fun μ:Fin N->ℝ=>ENNReal.ofReal |vdm μ| :=
      ENNReal.measurable_ofReal.comp (hvdm N).abs.measurable
    rw [lintegral_mul_const _ hm,DA hl]
    rw [←mul_assoc,<-ENNReal.ofReal_mul (by positivity)]
    have: |vdm lam| /(N !:ℝ)* |vdm lam| =1/(N !:ℝ)*vdm lam^2:=by
      rw [←sq_abs];ring
    rw [this,ENNReal.ofReal_mul (by positivity)]
    ring
  rw [step1,step2,step3,step4,step5]
  simp only [C]
  ring
theorem zQf0 (N:ℕ):zQ3z N:=by
 induction N with
 | zero=>exact zQ9w
 | succ N ih=>exact zQ9x N ih
end OMA.Weyl
end
section
open Finset Matrix MeasureTheory Function Set
open scoped ENNReal NNReal Nat
namespace OMA.Weyl
variable {N:ℕ}
lemma zQfm (σ:Equiv.Perm (Fin N)):
    MeasurePreserving (fun v:Fin N->ℝ=>v∘σ) volume volume:=by
  have h:=measurePreserving_piCongrLeft (fun _:Fin N=>(volume:Measure ℝ)) σ.symm
  have e:(MeasurableEquiv.piCongrLeft (fun _:Fin N=>ℝ) σ.symm:(Fin N->ℝ)->(Fin N->ℝ))=
      fun v=>v∘σ:=by
    funext v i
    simp [MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft']
  rw [e] at h
  simpa [volume_pi] using h
def zQ8f (σ:Equiv.Perm (Fin N)):Set (Fin N->ℝ):=(fun v=>v∘σ) ⁻¹' Ord N
lemma zQ6x (σ:Equiv.Perm (Fin N)):MeasurableSet (zQ8f σ):=
 (zQ2t N).measurableSet.preimage (zQfm σ).measurable
lemma zQbl:Pairwise (Disjoint on (zQ8f (N:=N))):=by
 intro σ τ hστ
 rw [Function.onFun,Set.disjoint_left]
 intro v h1 h2
 apply hστ
 have hr:Set.range (v∘σ)=Set.range (v∘τ):=by
  rw [Set.range_comp,Set.range_comp,σ.range_eq_univ,τ.range_eq_univ]
 have heq:v∘σ=v∘τ:=(StrictAnti.range_inj h1 h2).mp hr
 have hinj:Function.Injective v:=by
  intro a b hab
  have:=(h1.injective (a₁:=σ.symm a) (a₂:=σ.symm b) (by simp [hab]))
  simpa using this
 ext i
 have:=congrFun heq i
 exact congrArg Fin.val (hinj this)
lemma zQf1 {v:Fin N->ℝ} (hv:Function.Injective v):∃ σ,v∈zQ8f σ:=by
 refine ⟨Tuple.sort v*(Fin.revPerm:Equiv.Perm (Fin N)),?_⟩
 have zQnq:=Tuple.monotone_sort v
 have zQnr:Antitone (v∘⇑(Tuple.sort v*(Fin.revPerm:Equiv.Perm (Fin N)))):=by
  intro i j hij
  simp only [Function.comp_apply,Equiv.Perm.coe_mul]
  exact zQnq (Fin.rev_le_rev.mpr hij)
 exact zQnr.strictAnti_of_injective (hv.comp (Equiv.injective _))
lemma zQ7s (N:ℕ):volume {v:Fin N->ℝ | ¬Function.Injective v}=0:=by
  have zQr:{v:Fin N->ℝ | ¬Function.Injective v}⊆
      ⋃ i:Fin N,⋃ j:Fin N,⋃ (_:i≠j),{v:Fin N->ℝ | v i=v j}:=by
    intro v hv
    simp only [Function.Injective,not_forall,Set.mem_setOf_eq,exists_prop] at hv
    obtain ⟨i,j,hij,hne⟩:=hv
    simp only [Set.mem_iUnion,Set.mem_setOf_eq]
    exact ⟨i,j,hne,hij⟩
  refine measure_mono_null zQr ?_
  refine measure_iUnion_null fun i=>measure_iUnion_null fun j=>measure_iUnion_null fun hij=>?_
  let L:(Fin N->ℝ)→ₗ[ℝ] ℝ:=
    (LinearMap.proj i:(Fin N->ℝ)→ₗ[ℝ] ℝ)-(LinearMap.proj j:(Fin N->ℝ)→ₗ[ℝ] ℝ)
  have hker:{v:Fin N->ℝ | v i=v j}=(LinearMap.ker L:Set (Fin N->ℝ)):=by
    ext v;simp [L,sub_eq_zero]
  rw [hker]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have:Pi.single i (1:ℝ)∈LinearMap.ker L:=by rw [htop];trivial
  simp [L,Pi.single_apply,hij.symm] at this
theorem zQcl (f:(Fin N->ℝ)->ℝ≥0∞) (hf:Measurable f)
 (hsym:∀ σ:Equiv.Perm (Fin N),∀ v,f (v∘σ)=f v):
 ∫⁻ v,f v=(N !:ℝ≥0∞)*∫⁻ v in Ord N,f v:=by
 have hcov:∀ᵐ v ∂(volume:Measure (Fin N->ℝ)),v∈⋃ σ,zQ8f σ:=by
  rw [ae_iff]
  refine measure_mono_null (fun v hv=>?_) (zQ7s N)
  simp only [Set.mem_setOf_eq,Set.mem_iUnion,not_exists] at hv ⊢
  intro hinj
  obtain ⟨σ,hσ⟩:=zQf1 hinj
  exact hv σ hσ
 conv_lhs=>rw [←Measure.restrict_eq_self_of_ae_mem hcov]
 rw [lintegral_iUnion zQ6x zQbl,tsum_fintype]
 have h1:∀ σ:Equiv.Perm (Fin N),∫⁻ v in zQ8f σ,f v=∫⁻ v in Ord N,f v:=by
  intro σ
  have e:∀ v,f v=f (v∘σ):=fun v=>(hsym σ v).symm
  simp_rw [zQ8f]
  conv_lhs=>arg 2;ext v;rw [e v]
  exact (zQfm σ).setLIntegral_comp_preimage (zQ2t N).measurableSet hf
 simp_rw [h1]
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
lemma zQ9y (σ:Equiv.Perm (Fin N)) (v:Fin N->ℝ):vdm (v∘σ)^2=vdm v^2:=by
 rw [←zQp,<-zQp]
 have:vandermonde (v∘σ)=(vandermonde v).submatrix σ id:=by
  ext i j;simp [vandermonde_apply]
 rw [this,det_permute,mul_pow]
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h<;>simp [h]
lemma zQ8w {ψ:Matrix (Fin N) (Fin N) ℂ->ℝ≥0∞} (hψ:zQ2s ψ)
 (σ:Equiv.Perm (Fin N)) (v:Fin N->ℝ):
 ψ (diagonal fun i=>((v∘σ) i:ℂ))=ψ (diagonal fun i=>(v i:ℂ)):=by
 have:=zQ3b σ.symm (fun i=>(v i:ℂ))
 rw [Equiv.symm_symm] at this
 rw [show (diagonal fun i=>((v∘σ) i:ℂ))=diagonal ((fun i=>(v i:ℂ))∘σ) from rfl,<-this,
  hψ _ (zQ3x _)]
theorem zQiw (N:ℕ):
    ∃ c : ENNReal,c≠0∧c≠⊤∧∀ ψ:Matrix (Fin N) (Fin N) ℂ->ENNReal,Measurable ψ->
      (∀ U∈Matrix.unitaryGroup (Fin N) ℂ,∀ M,ψ (U*M*star U)=ψ M)->
      ∫⁻ A:Fin N->Fin N->ℝ,ψ (zQ0 A)=
        c *∫⁻ lam:Fin N->ℝ,ψ (Matrix.diagonal fun i=>(lam i:ℂ))*
          ENNReal.ofReal ((∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i))^2):=by
  obtain ⟨c,hc0,hct,hc⟩:=zQf0 N
  have hN:(N !:ℝ≥0∞)≠0:=by exact_mod_cast (Nat.factorial_pos N).ne'
  have hNt:(N !:ℝ≥0∞)≠⊤:=ENNReal.natCast_ne_top _
  refine ⟨c*(N !:ℝ≥0∞)⁻¹,mul_ne_zero hc0 (ENNReal.inv_ne_zero.mpr hNt),
    ENNReal.mul_ne_top hct (ENNReal.inv_ne_top.mpr hN),fun ψ hψm hψ=>?_⟩
  rw [hc ψ hψm hψ]
  have hvdm:Continuous (vdm (m:=N)):=by
    unfold vdm
    exact continuous_finset_prod _ fun i _=>continuous_finset_prod _ fun j _=>
      (continuous_apply j).sub (continuous_apply i)
  have hgm:Measurable fun lam:Fin N->ℝ=>
      ψ (diagonal fun i=>(lam i:ℂ))*ENNReal.ofReal (vdm lam^2):=
    (hψm.comp (Continuous.measurable (by fun_prop))).mul
      (ENNReal.measurable_ofReal.comp (hvdm.pow 2).measurable)
  have hs:=zQcl _ hgm (fun σ v=>by
    rw [zQ8w hψ σ v,zQ9y])
  change c*∫⁻ lam in Ord N,ψ (diagonal fun i=>(lam i:ℂ))*ENNReal.ofReal (vdm lam^2)=
    c*(N !:ℝ≥0∞)⁻¹*∫⁻ lam,ψ (diagonal fun i=>(lam i:ℂ))*ENNReal.ofReal (vdm lam^2)
  rw [hs,mul_assoc,<-mul_assoc ((N !:ℝ≥0∞)⁻¹),ENNReal.inv_mul_cancel hN hNt,one_mul]
end OMA.Weyl
end
section
open MeasureTheory
namespace OMA.Weyl
noncomputable local instance instMSUG (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
theorem hW (N:ℕ):∃ c:ENNReal,c≠0∧c≠⊤∧
    ∀ ψ : Matrix (Fin N) (Fin N) ℂ->ENNReal,Measurable ψ->
      (∀ U∈Matrix.unitaryGroup (Fin N) ℂ,∀ M,ψ (U*M*star U)=ψ M)->
      ∫⁻ A:Fin N->Fin N->ℝ,ψ (OMA.WeylU.zQ0 A)=c*∫⁻ lam:Fin N->ℝ,
        ψ (Matrix.diagonal fun i=>(lam i:ℂ))*
          ENNReal.ofReal ((∏ i:Fin N,∏ j∈Finset.Ioi i,(lam j-lam i))^2):=
  zQiw N
theorem zQ3s (N:ℕ) (μ:Measure (Matrix.unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) (f:Matrix.unitaryGroup (Fin N) ℂ->ENNReal) (hf:Measurable f)
    (hcl:∀ g V:Matrix.unitaryGroup (Fin N) ℂ,f (g*V*g⁻¹)=f V):
    ∫⁻ U,f U ∂μ=(ENNReal.ofReal ((N.factorial:ℝ)*(2*Real.pi)^N))⁻¹*
      ∫⁻ θ in Set.univ.pi (fun _:Fin N=>Set.Ioo (-Real.pi) Real.pi),
        f (OMA.WeylU.zQd θ)*ENNReal.ofReal (OMA.WeylU.Vf θ):=
  OMA.WeylU.zQ6m (hW N) μ zQ8 f hf hcl
theorem zQ4a (N:ℕ) (μ:Measure (Matrix.unitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) (Φ:Matrix.unitaryGroup (Fin N) ℂ->ℂ) (hΦ:Continuous Φ)
    (hcl:∀ g U:Matrix.unitaryGroup (Fin N) ℂ,Φ (g*U*g⁻¹)=Φ U):
    ∫ U,Φ U ∂μ=((N.factorial:ℂ)*(2*Real.pi)^N)⁻¹*
      ∫ θ in Set.univ.pi (fun _:Fin N=>Set.Ioo (-Real.pi) Real.pi),
        Φ (OMA.WeylU.zQd θ)*∏ i:Fin N,∏ j∈Finset.Ioi i,
          ((Complex.normSq (Complex.exp (θ i*Complex.I)-Complex.exp (θ j*Complex.I)):ℝ):ℂ):=
  OMA.WeylU.zQdi N (hW N) μ zQ8 Φ hΦ hcl
end OMA.Weyl
end
section
open MeasureTheory OMA.HaarProj Module
open scoped Matrix
namespace OMA.DS
noncomputable section
section Sandwich
variable {Ω κ:Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ]
variable {μ:Measure Ω} {M:Ω->Matrix κ κ ℂ} {G:Set (Matrix κ κ ℂ)}
def zQ2n (A B:Matrix κ κ ℂ):(κ×κ->ℂ)→ₗ[ℂ] (κ×κ->ℂ) where
 toFun v p:=(A*zQe v*Bᴴ) p.1 p.2
 map_add' v w:=by
    funext p
    simp only [zQ7c,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,Pi.add_apply]
 map_smul' c v:=by
    funext p
    simp only [zQ6a,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
     Pi.smul_apply,RingHom.id_apply]
lemma zQbm (A B:Matrix κ κ ℂ) (v:κ×κ->ℂ) (p:κ×κ):
 zQ2n A B v p=(A*zQe v*Bᴴ) p.1 p.2:=rfl
lemma zQ61 (A B:Matrix κ κ ℂ) (v:κ×κ->ℂ):
 zQe (zQ2n A B v)=A*zQe v*Bᴴ:=by
 ext i j;rfl
lemma zQdw {A B:Matrix κ κ ℂ} (hA:∀ g∈G,g*A=A*g) (hB:∀ g∈G,g*B=B*g)
    (hu:∀ g∈G,gᴴ*g=1∧g*gᴴ=1) {v:κ×κ->ℂ} (hv:v∈commutant G):
    zQ2n A B v∈commutant G:=by
  intro g hg
  rw [zQ61]
  have hX:=hv g hg
  have hBg:g*Bᴴ=Bᴴ*g:=by
    have e1:Bᴴ*gᴴ=gᴴ*Bᴴ:=by
      rw [←Matrix.conjTranspose_mul,<-Matrix.conjTranspose_mul,hB g hg]
    calc g*Bᴴ=g*Bᴴ*(gᴴ*g):=by rw [(hu g hg).1,Matrix.mul_one]
      _=g*(Bᴴ*gᴴ)*g:=by simp only [Matrix.mul_assoc]
      _=g*(gᴴ*Bᴴ)*g:=by rw [e1]
      _=(g*gᴴ)*Bᴴ*g:=by simp only [Matrix.mul_assoc]
      _=Bᴴ*g:=by rw [(hu g hg).2,Matrix.one_mul]
  calc g*(A*zQe v*Bᴴ)=(g*A)*zQe v*Bᴴ:=by simp only [Matrix.mul_assoc]
    _=A*(g*zQe v)*Bᴴ:=by rw [hA g hg];simp only [Matrix.mul_assoc]
    _=A*zQe v*(g*Bᴴ):=by rw [hX];simp only [Matrix.mul_assoc]
    _=A*zQe v*Bᴴ*g:=by rw [hBg];simp only [Matrix.mul_assoc]
lemma zQbn (A B X:Matrix κ κ ℂ) (i j:κ):
 (A*X*Bᴴ) i j=∑ k,∑ l,A i k*X k l*star (B j l):=by
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
 rw [Finset.sum_comm]
lemma zQcm (h:HaarData μ M G) (A B:Matrix κ κ ℂ) (a b:κ):
    Integrable (fun ω=>(M ω*A) a a*star ((M ω*B) b b)) μ:=by
  have e:∀ ω,(M ω*A) a a*star ((M ω*B) b b)=
      ∑ k,∑ l,M ω a k*(A k a*star (B l b))*star (M ω b l):=by
    intro ω
    simp only [Matrix.mul_apply,star_sum,star_mul',Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun l _=>?_
    ring
  simp_rw [e]
  exact integrable_finset_sum _ fun k _=>integrable_finset_sum _ fun l _=>
    h.zQ4x a k b l _
theorem zQ5b (h:HaarData μ M G) (A B:Matrix κ κ ℂ):
    ∫ ω,(M ω*A).trace*star (M ω*B).trace ∂μ=
      LinearMap.trace ℂ _ (avg h∘ₗ zQ2n A B):=by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (κ×κ)),LinearMap.toMatrix_eq_toMatrix',
    Matrix.trace]
  simp only [Matrix.diag,LinearMap.toMatrix'_apply,LinearMap.comp_apply,zQ5c]
  have zQmg:∀ (p:κ×κ) ω,(M ω*zQe (zQ2n A B (Pi.single p 1))*(M ω)ᴴ) p.1 p.2=
      (M ω*A) p.1 p.1*star ((M ω*B) p.2 p.2):=by
    intro p ω
    rw [zQ61]
    have e:M ω*(A*zQe (Pi.single p 1)*Bᴴ)*(M ω)ᴴ=
        (M ω*A)*zQe (Pi.single p 1)*(M ω*B)ᴴ:=by
      rw [Matrix.conjTranspose_mul];simp only [Matrix.mul_assoc]
    rw [e,zQbn]
    simp only [zQ2d,Pi.single_apply,Prod.ext_iff]
    simp [ite_and,Finset.sum_ite_eq']
  simp_rw [zQmg]
  rw [←integral_finset_sum _ fun p _=>zQcm h A B p.1 p.2]
  congr 1
  funext ω
  rw [Fintype.sum_prod_type]
  simp only [Matrix.trace,Matrix.diag,star_sum,Finset.sum_mul_sum]
end Sandwich
section Perm
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℕ}
lemma zQas (α σ:Equiv.Perm (Fin p)):
 (zQj α:Matrix (Fin p->ι) (Fin p->ι) ℂ)*zQj σ=zQj (σ*α):=by
 ext I J
 rw [Matrix.mul_apply,Finset.sum_eq_single (I∘α.symm)]
 · simp only [zQj,Matrix.of_apply]
   have h1:I=(I∘α.symm)∘α:=by funext s;simp
   rw [if_pos h1,one_mul]
   have h2:(I∘α.symm=J∘σ)↔(I=J∘⇑(σ*α)):=by
      constructor
      · intro h;funext s;have:=congrFun h (α s);simpa using this
      · intro h;funext s;rw [h];simp
   exact if_congr h2 rfl rfl
 · intro K _ hK
   simp only [zQj,Matrix.of_apply]
   rw [if_neg,zero_mul]
   intro hI;apply hK;rw [hI];funext s;simp
 · intro h;exact absurd (Finset.mem_univ _) h
lemma zQ6f (β:Equiv.Perm (Fin p)):
 (zQj β:Matrix (Fin p->ι) (Fin p->ι) ℂ)ᴴ=zQj β⁻¹:=by
 ext I J
 simp only [Matrix.conjTranspose_apply,zQj,Matrix.of_apply]
 have h:(J=I∘β)↔(I=J∘⇑β⁻¹):=by
  constructor
  · intro h;funext s;rw [h];simp
  · intro h;funext s;rw [h];simp
 rw [apply_ite star,star_one,star_zero]
 exact if_congr h rfl rfl
lemma zQ9z (α β σ:Equiv.Perm (Fin p)):
    zQ2n (zQj α:Matrix (Fin p->ι) (Fin p->ι) ℂ) (zQj β) (zQ1s σ)=
      zQ1s (β⁻¹*(σ*α)):=by
  funext q
  rw [zQbm,zQ6n,zQas,zQ6f,zQas]
  rfl
variable {Ω:Type*} [MeasurableSpace Ω]
theorem zQ7t {μ:Measure Ω} {M:Ω->Matrix (Fin p->ι) (Fin p->ι) ℂ}
 (h:HaarData μ M (zQ2e p '' zQi ι)) (hp:p<=Fintype.card ι)
 (α β:Equiv.Perm (Fin p)):
 LinearMap.trace ℂ _ (zQ2n (zQj α) (zQj β)∘ₗ avg h)=
  ((Finset.univ.filter fun σ:Equiv.Perm (Fin p)=>β⁻¹*(σ*α)=σ).card:ℂ):=by
 classical
 set C:=commutant (zQ2e p '' zQi ι) with hC
 set S:=zQ2n (zQj α:Matrix (Fin p->ι) (Fin p->ι) ℂ) (zQj β) with hS
 have zQ5m:∀ (γ:Equiv.Perm (Fin p)),∀ g∈zQ2e p '' zQi ι,
  g*(zQj γ:Matrix (Fin p->ι) (Fin p->ι) ℂ)=zQj γ*g:=by
  rintro γ _ ⟨W,_,rfl⟩
  exact zQ5d W γ
 have hSC:∀ v∈C,S v∈C:=fun v hv=>zQdw (zQ5m α) (zQ5m β) h.unit hv
 have hf:∀ x,(S∘ₗ avg h) x∈C:=fun x=>hSC _ (zQkf h x)
 rw [←LinearMap.trace_restrict_eq_of_forall_mem C (S∘ₗ avg h) hf]
 have hli:=zQ4o (ι:=ι) hp
 let b:Basis (Equiv.Perm (Fin p)) ℂ C:=
  (Basis.span hli).map (LinearEquiv.ofEq _ _ (zQ8m hp).symm)
 have hb:∀ σ,((b σ:C):(Fin p->ι)×(Fin p->ι)->ℂ)=zQ1s σ:=by
  intro σ
  simp only [b,Basis.map_apply,LinearEquiv.coe_ofEq_apply,Basis.span_apply]
 have key:∀ σ,(S∘ₗ avg h).restrict (fun x _=>hf x) (b σ)=b (β⁻¹*(σ*α)):=by
  intro σ
  apply Subtype.ext
  rw [LinearMap.restrict_coe_apply,hb,hb,LinearMap.comp_apply,zQkg h _ (zQ5s σ),
   hS,zQ9z]
 rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
 simp only [Matrix.diag,LinearMap.toMatrix_apply]
 simp_rw [key,Basis.repr_self,Finsupp.single_apply]
 rw [Finset.sum_boole]
theorem zQ62 {μ:Measure Ω} {M:Ω->Matrix ι ι ℂ}
 (h:HaarData μ M (zQi ι)) (hp:p<=Fintype.card ι) (α β:Equiv.Perm (Fin p)):
 ∫ ω,(zQm p (M ω)*zQj α).trace*star (zQm p (M ω)*zQj β).trace ∂μ=
   ((Finset.univ.filter fun σ:Equiv.Perm (Fin p)=>β⁻¹*(σ*α)=σ).card:ℂ):=by
 have h':=h.map (zQ2e p) (zQak p) fun g hg=>zQdk p (h.unit g hg)
 have e1:=zQ5b h' (zQj α) (zQj β)
 rw [LinearMap.trace_comp_comm',zQ7t h' hp α β] at e1
 exact e1
end Perm
end
end OMA.DS
end
section
open MeasureTheory OMA.HaarProj Module
open scoped Matrix
namespace OMA.DS
noncomputable section
section Walks
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def Wt {T:Type*} [Fintype T] [DecidableEq T] (U:Matrix ι ι ℂ) (α:Equiv.Perm T):ℂ:=
 ∑ I:T->ι,∏ t,U (I t) (I (α t))
lemma zQ4j {p:ℕ} (U:Matrix ι ι ℂ) (α:Equiv.Perm (Fin p)):
 (zQm p U*zQj α).trace=Wt U α:=by
 unfold Wt
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
 refine Finset.sum_congr rfl fun I _=>?_
 rw [Finset.sum_eq_single (I∘α)]
 · simp [zQm,zQj]
 · intro J _ hJ
   simp only [zQj,Matrix.of_apply]
   rw [if_neg hJ,mul_zero]
 · intro h;exact absurd (Finset.mem_univ _) h
lemma zQ53 {T T':Type*} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
 (U:Matrix ι ι ℂ) (e:T≃T') (α:Equiv.Perm T):
 Wt U (e.permCongr α)=Wt U α:=by
 unfold Wt
 refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι)) _ _ (fun I=>?_)
 refine (Fintype.prod_equiv e _ _ (fun t=>?_)).symm
 simp [Equiv.permCongr_apply,Equiv.arrowCongr_apply]
lemma zQf2 {A B:Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
 (U:Matrix ι ι ℂ) (α:Equiv.Perm A) (β:Equiv.Perm B):
 Wt U (Equiv.Perm.sumCongr α β)=Wt U α*Wt U β:=by
 unfold Wt
 rw [Finset.sum_mul_sum,<-Fintype.sum_prod_type']
 refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B ι) _ _ (fun I=>?_)
 rw [Fintype.prod_sum_type]
 simp [Equiv.Perm.sumCongr_apply]
lemma zQ7u {M:Type*} [AddCommMonoid M] {m:ℕ} (F:(Fin (m+1)->ι)->M):
 ∑ J:Fin (m+1)->ι,F J=∑ j:ι,∑ J':Fin m->ι,F (Fin.cons j J'):=by
 rw [←Fintype.sum_prod_type']
 exact (Fintype.sum_equiv (Fin.consEquiv fun _=>ι) _ _ (fun x=>rfl)).symm
lemma zQ8x (U:Matrix ι ι ℂ) (m:ℕ) (i k:ι):
 (U^(m+1)) i k=∑ J:Fin m->ι,∏ t:Fin (m+1),
      U ((Fin.cons i J:Fin (m+1)->ι) t) ((Fin.snoc J k:Fin (m+1)->ι) t):=by
 induction m generalizing i with
 | zero=>
   simp [Fin.snoc]
 | succ m ih=>
   rw [pow_succ',Matrix.mul_apply]
   simp_rw [ih]
   rw [zQ7u]
   refine Finset.sum_congr rfl fun j _=>?_
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun J' _=>?_
   conv_rhs=>rw [Fin.prod_univ_succ]
   simp only [Fin.cons_zero,Fin.cons_succ,<-Fin.cons_snoc_eq_snoc_cons]
lemma zQbo (m:ℕ) (i:ι) (J:Fin m->ι) (t:Fin (m+1)):
 (Fin.cons i J:Fin (m+1)->ι) (finRotate (m+1) t)=(Fin.snoc J i:Fin (m+1)->ι) t:=by
 induction t using Fin.lastCases with
 | last=>rw [finRotate_last,Fin.cons_zero,Fin.snoc_last]
 | cast t=>rw [finRotate_succ_apply,Fin.coeSucc_eq_succ,Fin.cons_succ,Fin.snoc_castSucc]
lemma zQdx (U:Matrix ι ι ℂ) (m:ℕ):Wt U (finRotate (m+1))=(U^(m+1)).trace:=by
 unfold Wt
 rw [Matrix.trace]
 simp only [Matrix.diag,zQ8x]
 rw [zQ7u]
 refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun J _=>?_
 refine Finset.prod_congr rfl fun t _=>?_
 rw [zQbo]
end Walks
def blk:(ℓ:List ℕ)->Equiv.Perm (Fin (ℓ.map (·+1)).sum)
 | []=>1
 | L::ℓ=>(finSumFinEquiv).permCongr (Equiv.Perm.sumCongr (finRotate (L+1)) (blk ℓ))
lemma zQhq {ι:Type*} [Fintype ι] [DecidableEq ι] (U:Matrix ι ι ℂ):
    ∀ ℓ:List ℕ,Wt U (blk ℓ)=(ℓ.map fun L=>(U^(L+1)).trace).prod
  | []=>by
    change ∑ I:Fin 0->ι,∏ t:Fin 0,U (I t) (I ((1:Equiv.Perm (Fin 0)) t))=1
    simp
  | L ::ℓ=>by
    have h1:=zQ53 U (finSumFinEquiv:Fin (L+1)⊕Fin (ℓ.map (·+1)).sum≃_)
      (Equiv.Perm.sumCongr (finRotate (L+1)) (blk ℓ))
    rw [zQf2,zQdx,zQhq U ℓ] at h1
    exact h1
lemma zQ1q {α β:Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e:α≃β) (σ:Equiv.Perm α):(e.permCongr σ).cycleType=σ.cycleType:=by
  have h:e.permCongr σ=
      σ.extendDomain (e.trans (Equiv.subtypeUnivEquiv (p:=fun _:β=>True) fun _=>trivial).symm):=by
    ext b
    rw [Equiv.Perm.extendDomain_apply_subtype]
    · simp [Equiv.permCongr_apply,Equiv.subtypeUnivEquiv]
    · trivial
  rw [h,Equiv.Perm.cycleType_extendDomain]
lemma zQ7v {α β:Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (σ:Equiv.Perm α) (τ:Equiv.Perm β):
    (Equiv.Perm.sumCongr σ τ).cycleType=σ.cycleType+τ.cycleType:=by
  classical
  have zQ2c:Equiv.Perm.sumCongr σ τ=Equiv.Perm.sumCongr σ 1*Equiv.Perm.sumCongr 1 τ:=by
    rw [Equiv.Perm.sumCongr_mul,mul_one,one_mul]
  have zQns:(Equiv.Perm.sumCongr σ (1:Equiv.Perm β)).Disjoint (Equiv.Perm.sumCongr (1:Equiv.Perm α) τ):=by
    intro x
    cases x with
    | inl a=>right;simp
    | inr b=>left;simp
  have h1 :(Equiv.Perm.sumCongr σ (1:Equiv.Perm β)).cycleType=σ.cycleType:=by
    have e:Equiv.Perm.sumCongr σ (1:Equiv.Perm β)=
        σ.extendDomain (Equiv.ofInjective (Sum.inl:α->α⊕β) Sum.inl_injective):=by
      ext x
      cases x with
      | inl a=>
        exact (σ.extendDomain_apply_image
          (Equiv.ofInjective (Sum.inl:α->α⊕β) Sum.inl_injective) a).symm
      | inr b=>
        rw [Equiv.Perm.extendDomain_apply_not_subtype]
        · simp
        · simp
    rw [e,Equiv.Perm.cycleType_extendDomain]
  have h2 :(Equiv.Perm.sumCongr (1:Equiv.Perm α) τ).cycleType=τ.cycleType:=by
    have e:Equiv.Perm.sumCongr (1:Equiv.Perm α) τ=
        τ.extendDomain (Equiv.ofInjective (Sum.inr:β->α⊕β) Sum.inr_injective):=by
      ext x
      cases x with
      | inl a=>
        rw [Equiv.Perm.extendDomain_apply_not_subtype]
        · simp
        · simp
      | inr b=>
        exact (τ.extendDomain_apply_image
          (Equiv.ofInjective (Sum.inr:β->α⊕β) Sum.inr_injective) b).symm
    rw [e,Equiv.Perm.cycleType_extendDomain]
  rw [zQ2c,zQns.cycleType_mul,h1,h2]
lemma zQ54 (L:ℕ):
 (finRotate (L+1)).cycleType=if L=0 then 0 else {L+1}:=by
 rcases L with _ | L
 · rw [if_pos rfl,finRotate_one];exact Equiv.Perm.cycleType_one
 · rw [if_neg (Nat.succ_ne_zero L),cycleType_finRotate]
lemma zQ6q:∀ ℓ:List ℕ,
    (blk ℓ).cycleType=(ℓ.map fun L=>if L=0 then (0:Multiset ℕ) else {L+1}).sum
  | []=>by
    change (1:Equiv.Perm (Fin 0)).cycleType=0
    exact Equiv.Perm.cycleType_one
  | L ::ℓ=>by
    have h1:=zQ1q (finSumFinEquiv:Fin (L+1)⊕Fin (ℓ.map (·+1)).sum≃_)
      (Equiv.Perm.sumCongr (finRotate (L+1)) (blk ℓ))
    rw [zQ7v,zQ54,zQ6q ℓ] at h1
    exact h1
lemma zQdy {T:Type*} [Fintype T] [DecidableEq T] (α β:Equiv.Perm T):
    (Finset.univ.filter fun σ:Equiv.Perm T=>β⁻¹*(σ*α)=σ).card=
      if IsConj α β then Nat.card (Subgroup.centralizer {α}) else 0:=by
  classical
  have hiff:∀ σ:Equiv.Perm T,β⁻¹*(σ*α)=σ↔σ*α*σ⁻¹=β:=by
    intro σ
    constructor
    · intro h
      calc σ*α*σ⁻¹=β*(β⁻¹*(σ*α))*σ⁻¹:=by group
        _=β:=by rw [h];group
    · intro h;rw [←h];group
  split_ifs with hc
  · obtain ⟨τ,hτ⟩:=isConj_iff.mp hc
    have hZ:Nat.card (Subgroup.centralizer {α})=
        (Finset.univ.filter fun c:Equiv.Perm T=>c*α=α*c).card:=by
      rw [Nat.card_eq_fintype_card,<-Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun c=>Subgroup.mem_centralizer_singleton_iff)
    rw [hZ]
    refine Finset.card_bij (fun σ _=>τ⁻¹*σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hσ ⊢
      have h1:=(hiff σ).mp hσ
      have h2:σ*α=τ*α*τ⁻¹*σ:=by
        rw [hτ,<-h1];group
      calc τ⁻¹*σ*α=τ⁻¹*(σ*α):=by group
        _=τ⁻¹*(τ*α*τ⁻¹*σ):=by rw [h2]
        _=α*(τ⁻¹*σ):=by group
    · intro σ₁ _ σ₂ _ h
      simpa using h
    · intro c hc
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hc
      refine ⟨τ*c,?_,by group⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [hiff]
      calc τ*c*α*(τ*c)⁻¹=τ*(c*α)*c⁻¹*τ⁻¹:=by group
        _=τ*(α*c)*c⁻¹*τ⁻¹:=by rw [hc]
        _=β:=by rw [←hτ];group
  · rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro σ _ hσ
    exact hc (isConj_iff.mpr ⟨σ,(hiff σ).mp hσ⟩)
end
end OMA.DS
end
section
open MeasureTheory OMA.HaarProj Module
open scoped Matrix
namespace OMA.DS
noncomputable section
def zQ40 {K:ℕ} (a:Fin K->ℕ) (js:List (Fin K)):List ℕ:=
 js.flatMap fun j=>List.replicate (a j) (j:ℕ)
def lst {K:ℕ} (a:Fin K->ℕ):List ℕ:=zQ40 a (List.finRange K)
lemma zQc5 {K:ℕ} (a:Fin K->ℕ):∀ js:List (Fin K),
    ((zQ40 a js).map (·+1)).sum=(js.map fun j:Fin K=>((j:ℕ)+1)*a j).sum
  | []=>by simp [zQ40]
  | j ::js=>by
    have ih:=zQc5 a js
    simp only [zQ40] at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_replicate,
      List.sum_replicate,List.map_cons,List.sum_cons,smul_eq_mul,mul_comm]
lemma zQfn {K:ℕ} (a:Fin K->ℕ):((lst a).map (·+1)).sum=∑ j:Fin K,((j:ℕ)+1)*a j:=by
 rw [lst,zQc5,Fin.sum_univ_def]
lemma zQat {K:ℕ} (a:Fin K->ℕ) (f:ℕ->ℂ):∀ js:List (Fin K),
    ((zQ40 a js).map f).prod=(js.map fun j:Fin K=>f j^a j).prod
  | []=>by simp [zQ40]
  | j ::js=>by
    have ih:=zQat a f js
    simp only [zQ40] at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_replicate,
      List.prod_replicate,List.map_cons,List.prod_cons]
lemma zQix {K:ℕ} (a:Fin K->ℕ) (f:ℕ->ℂ):
 ((lst a).map f).prod=∏ j:Fin K,f j^a j:=by
 rw [lst,zQat,Fin.prod_univ_def]
lemma zQc6 {K:ℕ} (a:Fin K->ℕ):∀ js:List (Fin K),
    ((zQ40 a js).map fun L=>if L=0 then (0:Multiset ℕ) else {L+1}).sum=
      (js.map fun j:Fin K=>a j•(if (j:ℕ)=0 then (0:Multiset ℕ) else {(j:ℕ)+1})).sum
  | []=>by simp [zQ40]
  | j ::js=>by
    have ih:=zQc6 a js
    simp only [zQ40] at ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_replicate,
      List.sum_replicate,List.map_cons,List.sum_cons]
def zQy (K:ℕ):Finset (Fin K):=Finset.univ.filter fun j=>(j:ℕ)≠0
def mset {K:ℕ} (a:Fin K->ℕ):Multiset ℕ:=∑ j∈zQy K,a j•({(j:ℕ)+1}:Multiset ℕ)
lemma zQ4b {K:ℕ} (a:Fin K->ℕ):(blk (lst a)).cycleType=mset a:=by
 rw [zQ6q,lst,zQc6,<-Fin.sum_univ_def,mset,zQy,Finset.sum_filter]
 refine Finset.sum_congr rfl fun j _=>?_
 by_cases h:(j:ℕ)=0<;>simp [h]
lemma zQ6g {K:ℕ} (a:Fin K->ℕ) {j:Fin K} (hj:j∈zQy K):
 (mset a).count ((j:ℕ)+1)=a j:=by
 rw [mset,Multiset.count_sum',Finset.sum_eq_single j]
 · simp
 · intro i _ hij
   rw [Multiset.count_nsmul,Multiset.count_singleton,if_neg,mul_zero]
   intro h;apply hij;exact Fin.ext (by omega)
 · intro h;exact absurd hj h
lemma zQiy {K:ℕ} (a:Fin K->ℕ) (m:ℕ):
 m∈mset a↔∃ j∈zQy K,a j≠0∧m=(j:ℕ)+1:=by
 rw [mset,Multiset.mem_sum]
 simp only [Multiset.mem_nsmul,Multiset.mem_singleton]
lemma zQcn {K:ℕ} (a:Fin K->ℕ):
 (mset a).toFinset=((zQy K).filter fun j=>a j≠0).image fun j:Fin K=>(j:ℕ)+1:=by
 ext m
 rw [Multiset.mem_toFinset,zQiy,Finset.mem_image]
 constructor
 · rintro ⟨j,hj,ha,rfl⟩
   exact ⟨j,Finset.mem_filter.mpr ⟨hj,ha⟩,rfl⟩
 · rintro ⟨j,hj,rfl⟩
   exact ⟨j,(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2,rfl⟩
lemma zQiz {K:ℕ} (a:Fin K->ℕ):
 (mset a).sum=∑ j∈zQy K,((j:ℕ)+1)*a j:=by
 rw [mset,Multiset.sum_sum]
 refine Finset.sum_congr rfl fun j _=>?_
 rw [Multiset.sum_nsmul,Multiset.sum_singleton,smul_eq_mul,mul_comm]
lemma zQhr {K:ℕ} (a:Fin K->ℕ):
 (mset a).prod=∏ j∈zQy K,((j:ℕ)+1)^a j:=by
 rw [mset,Multiset.prod_sum]
 refine Finset.prod_congr rfl fun j _=>?_
 rw [Multiset.prod_nsmul,Multiset.prod_singleton]
lemma zQau {K:ℕ} (a:Fin K->ℕ):
 ∏ m∈(mset a).toFinset,((mset a).count m).factorial=∏ j∈zQy K,(a j).factorial:=by
 rw [zQcn,Finset.prod_image]
 · rw [Finset.prod_filter]
   refine Finset.prod_congr rfl fun j hj=>?_
   rw [zQ6g a hj]
   split_ifs with h
   · rfl
   · push Not at h;rw [h];rfl
 · intro i _ j _ h
   exact Fin.ext (by simpa using h)
lemma zQ6y {K:ℕ} (a:Fin K->ℕ):
    (∑ j:Fin K,((j:ℕ)+1)*a j-(mset a).sum).factorial*(mset a).prod*
      ∏ m∈(mset a).toFinset,((mset a).count m).factorial=
    ∏ j:Fin K,(((j:ℕ)+1)^a j*(a j).factorial):=by
  rw [zQiz,zQhr,zQau,Finset.prod_mul_distrib]
  rcases K with _ | K
  · simp [zQy]
  · have hS:zQy (K+1)=Finset.univ.map (Fin.succEmb K):=by
      ext j
      rw [Finset.mem_map]
      simp only [zQy,Finset.mem_filter,Finset.mem_univ,true_and,Fin.coe_succEmb]
      constructor
      · intro hj
        exact ⟨j.pred (fun h=>hj (by rw [h];rfl)),Fin.succ_pred _ _⟩
      · rintro ⟨i,rfl⟩
        exact Nat.succ_ne_zero _
    rw [hS,Finset.sum_map,Finset.prod_map,Finset.prod_map,Fin.sum_univ_succ,Fin.prod_univ_succ,
      Fin.prod_univ_succ]
    simp only [Fin.coe_succEmb,Fin.val_zero,zero_add,one_mul,one_pow,Nat.add_sub_cancel]
    ring
lemma zQj0 {K:ℕ} (a b:Fin K->ℕ) (hp:∑ j:Fin K,((j:ℕ)+1)*a j=∑ j:Fin K,((j:ℕ)+1)*b j)
    (h:mset a=mset b):a=b:=by
  have hS:∀ j∈zQy K,a j=b j:=fun j hj=>by
    rw [←zQ6g a hj,<-zQ6g b hj,h]
  rcases K with _ | K
  · funext j;exact j.elim0
  · funext j
    by_cases hj:j∈zQy (K+1)
    · exact hS j hj
    · have hj0:j=0:=by
        simp only [zQy,Finset.mem_filter,Finset.mem_univ,true_and,not_not] at hj
        exact Fin.ext hj
      subst hj0
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hp
      have zQq3:∑ i:Fin K,((i.succ:ℕ)+1)*a i.succ=∑ i:Fin K,((i.succ:ℕ)+1)*b i.succ:=
        Finset.sum_congr rfl fun i _=>by
          rw [hS i.succ (by simp [zQy])]
      simp only [Fin.val_zero,zero_add,one_mul] at hp
      omega
noncomputable local instance instMSUD (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUD (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
lemma zQ98 {n:ℕ} (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant):
    HaarData μ (fun U=>U.val) (zQi (Fin n)) where
  prob:=inferInstance
  meas F hF:=(hF.comp continuous_subtype_val).aestronglyMeasurable
  mem :=Filter.Eventually.of_forall fun U=>by
    refine ⟨?_,?_⟩
    · have:=Matrix.mem_unitaryGroup_iff'.mp U.2
      rwa [Matrix.star_eq_conjTranspose] at this
    · have:=Matrix.mem_unitaryGroup_iff.mp U.2
      rwa [Matrix.star_eq_conjTranspose] at this
  unit g hg:=hg
  inv g hg F hF:=by
    have hgU:g∈Matrix.unitaryGroup (Fin n) ℂ:=by
      rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose];exact hg.2
    exact integral_mul_left_eq_self (μ:=μ) (fun U:Matrix.unitaryGroup (Fin n) ℂ=>F U.val) ⟨g,hgU⟩
def mono {n K:ℕ} (a b:Fin K->ℕ) (U:Matrix (Fin n) (Fin n) ℂ):ℂ:=
 ∏ j:Fin K,((U^((j:ℕ)+1)).trace)^a j*(starRingEnd ℂ) ((U^((j:ℕ)+1)).trace)^b j
lemma zQav {n K:ℕ} (a b:Fin K->ℕ):Continuous (mono (n:=n) a b):=by
 unfold mono
 refine continuous_finset_prod _ fun j _=>?_
 have ht:Continuous fun U:Matrix (Fin n) (Fin n) ℂ=>(U^((j:ℕ)+1)).trace:=
  (continuous_id.matrix_trace.comp (continuous_pow _):_)
 exact (ht.pow _).mul ((Complex.continuous_conj.comp ht).pow _)
lemma zQhs {n K:ℕ} (a:Fin K->ℕ) (U:Matrix (Fin n) (Fin n) ℂ):
 Wt U (blk (lst a))=∏ j:Fin K,((U^((j:ℕ)+1)).trace)^a j:=by
 rw [zQhq,zQix]
lemma zQkj {n K:ℕ} (a b:Fin K->ℕ) (U:Matrix (Fin n) (Fin n) ℂ):
 mono a b U=Wt U (blk (lst a))*star (Wt U (blk (lst b))):=by
 rw [zQhs,zQhs,mono,Finset.prod_mul_distrib,star_prod]
 congr 1
 refine Finset.prod_congr rfl fun j _=>?_
 rw [star_pow];rfl
lemma zQht {n K:ℕ} (a b:Fin K->ℕ) (c:ℂ) (hc: ‖c‖ =1) (U:Matrix (Fin n) (Fin n) ℂ):
    mono a b (c•U)=
      c^(((∑ j:Fin K,((j:ℕ)+1)*a j:ℕ):ℤ)-((∑ j:Fin K,((j:ℕ)+1)*b j:ℕ):ℤ))*mono a b U:=by
  have hc0:c≠0:=by intro h;rw [h,norm_zero] at hc;exact zero_ne_one hc
  have zQ1r:(starRingEnd ℂ) c=c⁻¹:=by
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq,hc];simp
  unfold mono
  have e:∀ j:Fin K,((c•U)^((j:ℕ)+1)).trace^a j*
      (starRingEnd ℂ) (((c•U)^((j:ℕ)+1)).trace)^b j=
      (c^(((j:ℕ)+1)*a j)*(c⁻¹)^(((j:ℕ)+1)*b j))*
        (((U^((j:ℕ)+1)).trace)^a j*(starRingEnd ℂ) ((U^((j:ℕ)+1)).trace)^b j):=by
    intro j
    rw [smul_pow,Matrix.trace_smul,smul_eq_mul,map_mul,map_pow,zQ1r,mul_pow,mul_pow,pow_mul,
      pow_mul]
    ring
  simp_rw [e]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum,zpow_sub₀ hc0,zpow_natCast,zpow_natCast,inv_pow,div_eq_mul_inv]
lemma zQ8y {n K:ℕ} (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) (a b:Fin K->ℕ)
    (hp:∑ j:Fin K,((j:ℕ)+1)*a j≠∑ j:Fin K,((j:ℕ)+1)*b j):
    ∫ U,mono a b U.val ∂μ=0:=by
  have h:=zQ98 μ zQ8
  set d:ℤ:=((∑ j:Fin K,((j:ℕ)+1)*a j:ℕ):ℤ)-((∑ j:Fin K,((j:ℕ)+1)*b j:ℕ):ℤ) with hd
  have hd0:d≠0:=by
    rw [hd,sub_ne_zero];exact_mod_cast hp
  set c:ℂ:=Complex.exp (Real.pi*Complex.I/d) with zQk3
  have hc: ‖c‖ =1:=by
    rw [zQk3,show (Real.pi:ℂ)*Complex.I/d=((Real.pi/d:ℝ):ℂ)*Complex.I by
      push_cast;ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcd:c^d=-1:=by
    rw [zQk3,<-Complex.exp_int_mul]
    have:(d:ℂ)*(Real.pi*Complex.I/d)=Real.pi*Complex.I:=by
      field_simp [show (d:ℂ)≠0 by exact_mod_cast hd0]
    rw [this,Complex.exp_pi_mul_I]
  have hg:c•(1:Matrix (Fin n) (Fin n) ℂ)∈zQi (Fin n):=by
    have hcc:(starRingEnd ℂ) c*c=1:=by
      rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hc];norm_num
    have hcc':c*(starRingEnd ℂ) c=1:=by rw [mul_comm];exact hcc
    refine ⟨?_,?_⟩
    · rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,smul_mul_smul_comm,Matrix.one_mul]
      rw [show star c*c=1 from hcc,one_smul]
    · rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,smul_mul_smul_comm,Matrix.one_mul]
      rw [show c*star c=1 from hcc',one_smul]
  have zQda:=h.inv _ hg (mono a b) (zQav a b)
  simp only [smul_mul_assoc,Matrix.one_mul] at zQda
  simp_rw [zQht a b c hc] at zQda
  rw [←hd,hcd,integral_const_mul] at zQda
  have:(2:ℂ)*∫ U,mono a b U.val ∂μ=0:=by linear_combination-zQda
  simpa using this
theorem zQhu (n K:ℕ) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) (a b:Fin K->ℕ) (ha:∑ j:Fin K,((j:ℕ)+1)*a j<=n)
    (hb:∑ j:Fin K,((j:ℕ)+1)*b j<=n):
    ∫ U,∏ j:Fin K,((U.val^((j:ℕ)+1)).trace)^a j*
      (starRingEnd ℂ) ((U.val^((j:ℕ)+1)).trace)^b j ∂μ=
      if a=b then ∏ j:Fin K,(((j:ℕ)+1:ℂ)^a j*((a j).factorial:ℂ)) else 0:=by
  change ∫ U,mono a b U.val ∂μ=_
  by_cases hp:∑ j:Fin K,((j:ℕ)+1)*a j=∑ j:Fin K,((j:ℕ)+1)*b j
  · have h:=zQ98 μ zQ8
    set p:=∑ j:Fin K,((j:ℕ)+1)*a j with zQjy
    let ea:Fin ((lst a).map (·+1)).sum≃Fin p:=finCongr (zQfn a)
    let eb:Fin ((lst b).map (·+1)).sum≃Fin p:=finCongr ((zQfn b).trans hp.symm)
    have e1:∀ U:Matrix (Fin n) (Fin n) ℂ,mono a b U=
        (zQm p U*zQj (ea.permCongr (blk (lst a)))).trace*
          star (zQm p U*zQj (eb.permCongr (blk (lst b)))).trace:=by
      intro U
      rw [zQkj,zQ4j,zQ4j,zQ53,zQ53]
    simp_rw [e1]
    rw [zQ62 h (by simpa using ha),zQdy]
    have zQ1r:IsConj (ea.permCongr (blk (lst a))) (eb.permCongr (blk (lst b)))↔a=b:=by
      rw [Equiv.Perm.isConj_iff_cycleType_eq,zQ1q,zQ1q,zQ4b,
        zQ4b]
      constructor
      · exact zQj0 a b hp
      · rintro rfl;rfl
    by_cases hab:a=b
    · rw [if_pos (zQ1r.mpr hab),if_pos hab,Equiv.Perm.nat_card_centralizer,zQ1q,
        zQ4b,Fintype.card_fin,zQ6y]
      push_cast
      rfl
    · rw [if_neg (fun h'=>hab (zQ1r.mp h')),if_neg hab]
      simp
  · rw [zQ8y μ zQ8 a b hp,if_neg]
    rintro rfl;exact hp rfl
end
end OMA.DS
end
section
open Filter MeasureTheory Complex
open scoped Topology Real NNReal ENNReal Nat
namespace OMA.P_arxiv_2409_03687
open OMA.S_arxiv_2409_03687
noncomputable def cgD (w:ℂ):ℝ≥0:=⟨Real.exp (-‖w‖ ^2)/π,by positivity⟩
lemma zQfo (w:ℂ):(cgD w:ℝ)=Real.exp (-‖w‖ ^2)/π:=rfl
lemma zQ63:Measurable cgD:=by
 have h:Measurable fun w:ℂ=>Real.exp (-‖w‖ ^2)/π:=by fun_prop
 exact h.subtype_mk
noncomputable def cg:Measure ℂ:=volume.withDensity (fun w=>(cgD w:ℝ≥0∞))
lemma zQ41 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g:ℂ->E):
 ∫ w,g w ∂cg=∫ w,(Real.exp (-‖w‖ ^2)/π)•g w:=by
 rw [cg,integral_withDensity_eq_integral_smul zQ63]
 rfl
lemma zQ2o:∫ w:ℂ,Real.exp (-‖w‖ ^2)=π:=by
 have:=GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=ℂ) (b:=1) one_pos
 simpa [Complex.finrank_real_complex] using this
instance cg_prob:IsProbabilityMeasure cg:=by
 constructor
 rw [cg,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
 have hint:Integrable (fun w:ℂ=>Real.exp (-‖w‖ ^2)/π):=by
  have h1:Integrable (fun w:ℂ=>Real.exp (-‖w‖ ^2)):=by
   by_contra h
   have:=integral_undef h
   rw [zQ2o] at this
   exact Real.pi_ne_zero this
  exact h1.div_const _
 have:=ofReal_integral_eq_lintegral_ofReal hint
  (Eventually.of_forall fun w=>by positivity)
 rw [integral_div,zQ2o,div_self Real.pi_ne_zero,ENNReal.ofReal_one] at this
 rw [this]
 congr 1
 funext w
 rw [←zQfo];simp
noncomputable def gam:Measure (ℂ× ℂ):=cg.prod cg
instance gam_prob:IsProbabilityMeasure gam:=by
 unfold gam;infer_instance
noncomputable def dlt (z:ℂ):ℝ:=Real.sqrt (-Real.log (1- ‖z‖ ^2)- ‖z‖ ^2)
noncomputable def Xlim (z:ℂ) (w:ℂ× ℂ):ℂ:=
 Complex.exp (z*w.1+(dlt z:ℂ)*w.2)*(w.1/(1-(‖z‖ :ℂ)^2))
lemma zQ2j (z:ℂ):Measurable (Xlim z):=by
 unfold Xlim;fun_prop
lemma zQ1t {z:ℂ} (hz: ‖z‖ <1):0<1- ‖z‖ ^2:=by
 have:=norm_nonneg z
 nlinarith
lemma zQhv {z:ℂ} (hz: ‖z‖ <1):dlt z^2=-Real.log (1- ‖z‖ ^2)- ‖z‖ ^2:=by
 unfold dlt
 rw [Real.sq_sqrt]
 have h:=zQ1t hz
 have:=Real.log_le_sub_one_of_pos h
 linarith
lemma zQ7w {z:ℂ} (hz: ‖z‖ <1) (w:ℂ× ℂ):
 ‖Xlim z w‖ =Real.exp ((z*w.1).re+dlt z*w.2.re)* ‖w.1‖ /(1- ‖z‖ ^2):=by
 have h:=zQ1t hz
 have e:(1-(‖z‖ :ℂ)^2)=((1- ‖z‖ ^2:ℝ):ℂ):=by push_cast;ring
 rw [Xlim,norm_mul,Complex.norm_exp,norm_div,e,Complex.norm_real,Real.norm_eq_abs,
  abs_of_pos h]
 simp [Complex.add_re,Complex.mul_re]
 ring
lemma zQbp {r:ℝ} (hr:0<r) (c:ℂ):((r^2:ℝ):ℂ)^c=(r:ℂ)^(2*c):=by
 have hlog:(Complex.log (r:ℂ)).im=0:=by
  rw [Complex.log_im,Complex.arg_ofReal_of_nonneg hr.le]
 rw [Complex.ofReal_pow,<-Complex.cpow_natCast,<-Complex.cpow_mul]
 · push_cast;ring_nf
 · simp only [Complex.mul_im,hlog,zero_mul,Complex.natCast_re,Complex.natCast_im,mul_zero,
      add_zero];linarith [Real.pi_pos]
 · simp only [Complex.mul_im,hlog,zero_mul,Complex.natCast_re,Complex.natCast_im,mul_zero,
      add_zero];exact Real.pi_pos.le
lemma zQ7x {c:ℂ} (hc:-1<c.re):
    ∫ r in Set.Ioi (0:ℝ),(r:ℂ)^(2*c+1)*(Real.exp (-r^2):ℂ)=
      Complex.Gamma (c+1)/2:=by
  have h:=integral_comp_rpow_Ioi (fun y:ℝ=>(y:ℂ)^c*(Real.exp (-y):ℂ)) (p:=2) two_ne_zero
  have hG:∫ y in Set.Ioi (0:ℝ),(y:ℂ)^c*(Real.exp (-y):ℂ)=Complex.Gamma (c+1):=by
    rw [Complex.Gamma_eq_integral (by simp;linarith),Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _=>?_
    simp only [add_sub_cancel_right];push_cast;ring
  rw [hG] at h
  rw [←h,eq_div_iff two_ne_zero,<-integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr=>?_
  have hr0:(0:ℝ)<r:=hr
  have hrc:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr0.ne'
  simp only [Complex.real_smul,abs_two,Real.rpow_two,show (2:ℝ)-1=1 by norm_num,Real.rpow_one]
  rw [zQbp hr0,Complex.cpow_add _ _ hrc,Complex.cpow_one]
  push_cast
  ring
lemma zQ3l (k:ℤ):
 ∫ θ in Set.Ioo (-π) π,Complex.exp ((k:ℂ)*Complex.I*θ)=if k=0 then 2*π else 0:=by
 rw [←integral_Ioc_eq_integral_Ioo,<-intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
 split_ifs with hk
 · subst hk;simp;ring
 · have hc:(k:ℂ)*Complex.I≠0:=mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
   rw [integral_exp_mul_complex hc]
   have h:Complex.exp ((k:ℂ)*Complex.I*(π:ℝ))=Complex.exp ((k:ℂ)*Complex.I*((-π:ℝ):ℂ)):=by
      have e:(k:ℂ)*Complex.I*(π:ℝ)=(k:ℂ)*Complex.I*((-π:ℝ):ℂ)+k*(2*π*Complex.I):=by
       push_cast;ring
      rw [e,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
   rw [h,sub_self,zero_div]
   simp
lemma zQkk (a b:ℂ):
    ∫ θ in Set.Ioo (-π) π,Complex.exp (a*Complex.exp (Complex.I*θ)+b*Complex.exp (-(Complex.I*θ)))=
      2*π*∑' k:ℕ,(a*b)^k/((k.factorial:ℂ)^2):=by
  set T:ℕ×ℕ->ℝ->ℂ:=fun p θ=>(a^p.1/p.1.factorial)*(b^p.2/p.2.factorial)*
    Complex.exp ((((p.1:ℤ)-p.2:ℤ):ℂ)*Complex.I*θ) with hT
  have hsa:Summable fun j:ℕ=> ‖a‖ ^j/j.factorial:=Real.summable_pow_div_factorial _
  have hsb:Summable fun l:ℕ=> ‖b‖ ^l/l.factorial:=Real.summable_pow_div_factorial _
  have zQdb:∀ p θ, ‖T p θ‖ =(‖a‖ ^p.1/p.1.factorial)*(‖b‖ ^p.2/p.2.factorial):=by
    intro p θ
    simp only [hT,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    rw [show ((((p.1:ℤ)-p.2:ℤ):ℂ)*Complex.I*θ)=((((p.1:ℤ)-p.2:ℤ):ℝ)*θ:ℝ)*Complex.I by
      push_cast;ring,Complex.norm_exp_ofReal_mul_I,mul_one]
  have zQk4:Summable fun p:ℕ×ℕ=>(‖a‖ ^p.1/p.1.factorial)*(‖b‖ ^p.2/p.2.factorial):=
    hsa.mul_of_nonneg hsb (fun _=>by positivity) (fun _=>by positivity)
  have zQmi:∀ θ:ℝ,HasSum (fun p=>T p θ)
      (Complex.exp (a*Complex.exp (Complex.I*θ)+b*Complex.exp (-(Complex.I*θ)))):=by
    intro θ
    have h1:=NormedSpace.expSeries_div_hasSum_exp (𝔸:=ℂ) (a*Complex.exp (Complex.I*θ))
    have h2:=NormedSpace.expSeries_div_hasSum_exp (𝔸:=ℂ) (b*Complex.exp (-(Complex.I*θ)))
    rw [←Complex.exp_eq_exp_ℂ] at h1 h2
    rw [Complex.exp_add]
    have h12:=h1.mul h2 (by
      refine Summable.of_norm ?_
      refine zQk4.congr fun p=>?_
      simp only [norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_exp,
        Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re]
      simp)
    have e:(fun p=>T p θ)=fun x:ℕ×ℕ=>(a*Complex.exp (Complex.I*θ))^x.1/x.1.factorial*
        ((b*Complex.exp (-(Complex.I*θ)))^x.2/x.2.factorial):=by
      funext p
      simp only [hT]
      rw [mul_pow,mul_pow,<-Complex.exp_nat_mul,<-Complex.exp_nat_mul]
      have:Complex.exp ((((p.1:ℤ)-p.2:ℤ):ℂ)*Complex.I*θ)=
          Complex.exp (p.1*(Complex.I*θ))*Complex.exp (p.2*(-(Complex.I*θ))):=by
        rw [←Complex.exp_add];push_cast;ring_nf
      rw [this];ring
    rw [e];exact h12
  have hint:∀ p,Integrable (T p) (volume.restrict (Set.Ioo (-π) π)):=by
    intro p
    refine Integrable.mono' (integrable_const ((‖a‖ ^p.1/p.1.factorial)*(‖b‖ ^p.2/p.2.factorial)))
      (by simp only [hT];fun_prop) (Filter.Eventually.of_forall fun θ=>(zQdb p θ).le)
  have zQnt:Summable fun p=>∫ θ in Set.Ioo (-π) π, ‖T p θ‖ :=by
    simp_rw [zQdb,integral_const,smul_eq_mul]
    exact zQk4.mul_left _
  rw [show (fun θ:ℝ=>Complex.exp (a*Complex.exp (Complex.I*θ)+b*Complex.exp (-(Complex.I*θ))))=
    fun θ=>∑' p,T p θ from funext fun θ=>(zQmi θ).tsum_eq.symm]
  rw [←integral_tsum_of_summable_integral_norm hint zQnt]
  have zQ5o:∀ p:ℕ×ℕ,∫ θ in Set.Ioo (-π) π,T p θ=
      if p.1=p.2 then 2*π*((a*b)^p.1/((p.1.factorial:ℂ)^2)) else 0:=by
    intro p
    simp only [hT]
    rw [integral_const_mul,zQ3l]
    by_cases h:p.1=p.2
    · have:((p.1:ℤ)-p.2)=0:=by omega
      rw [if_pos this,if_pos h,h];push_cast;ring
    · have:((p.1:ℤ)-p.2)≠0:=by omega
      rw [if_neg this,if_neg h];simp
  simp_rw [zQ5o]
  rw [←tsum_mul_left]
  have zQ42:Function.Injective fun k:ℕ=>(k,k):=fun i j h=>(Prod.mk.inj h).1
  rw [←zQ42.tsum_eq]
  · simp
  · intro p hp
    simp only [Function.mem_support,ne_eq,ite_eq_right_iff,Classical.not_imp] at hp
    exact ⟨p.1,Prod.ext rfl hp.1⟩
lemma zQco {x:ℂ} (hx:0<x.re) (k:ℕ):
    Complex.Gamma (x+k)=(ascPochhammer ℂ k).eval x*Complex.Gamma x:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have hne:x+k≠0:=by
      intro h;have:=congrArg Complex.re h;simp at this;linarith [Nat.cast_nonneg (α:=ℝ) k]
    rw [ascPochhammer_succ_eval,show x+((k+1:ℕ):ℂ)=(x+k)+1 by push_cast;ring,
      Complex.Gamma_add_one _ hne,ih]
    ring
lemma zQcp (s w:ℂ) (hs:-1<s.re):
    ∑' k:ℕ,w^k/((k.factorial:ℂ)^2)*Complex.Gamma (s+1+k)=
      Complex.Gamma (s+1)*kummerAtOne (s+1) w:=by
  unfold kummerAtOne
  rw [←tsum_mul_left]
  congr 1;funext k
  rw [zQco (by simp;linarith)]
  ring
lemma zQ5v (r θ:ℝ):Complex.polarCoord.symm (r,θ)=(r:ℂ)*Complex.exp (Complex.I*θ):=by
 rw [Complex.polarCoord_symm_apply,mul_comm Complex.I,Complex.exp_mul_I,<-Complex.ofReal_cos,
    <-Complex.ofReal_sin]
lemma zQgc (s z:ℂ) (r θ:ℝ):
    2 * s*(((z*((r:ℂ)*Complex.exp (Complex.I*θ))).re:ℝ):ℂ)=
      (s*r*z)*Complex.exp (Complex.I*θ)+
        (s*r*(starRingEnd ℂ) z)*Complex.exp (-(Complex.I*θ)):=by
  rw [Complex.re_eq_add_conj]
  have hc:(starRingEnd ℂ) (Complex.exp (Complex.I*θ))=Complex.exp (-(Complex.I*θ)):=by
    rw [←Complex.exp_conj];congr 1;simp [Complex.conj_ofReal]
  simp only [map_mul,Complex.conj_ofReal,hc]
  ring
noncomputable def Hrad (s z:ℂ) (r:ℝ):ℂ:=
 2 *(r:ℂ)^(2*s+1)*(Real.exp (-r^2):ℂ)*
   ∑' k:ℕ,(s^2*((‖z‖ :ℂ)^2))^k*(r:ℂ)^(2*k)/((k.factorial:ℂ)^2)
lemma zQcq (s z:ℂ) {r:ℝ} (hr0:0<r):
    ∫ θ in Set.Ioo (-π) π,((r*(Real.exp (-r^2)/π):ℝ):ℂ)*(r:ℂ)^(2*s)*
        Complex.exp ((s*r*z)*Complex.exp (Complex.I*θ)+
          (s*r*(starRingEnd ℂ) z)*Complex.exp (-(Complex.I*θ)))=
      Hrad s z r:=by
  rw [integral_const_mul,zQkk]
  unfold Hrad
  have hz:(s*r*z)*(s*r*(starRingEnd ℂ) z)=s^2*((‖z‖ :ℂ)^2)*(r:ℂ)^2:=by
    rw [show (s*r*z)*(s*r*(starRingEnd ℂ) z)=s^2*(r:ℂ)^2*(z*(starRingEnd ℂ) z) by ring,
      Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast;ring
  simp_rw [hz,mul_pow,<-pow_mul]
  rw [←tsum_mul_left,<-tsum_mul_left,<-tsum_mul_left]
  congr 1;funext k
  have hr:(r:ℂ)^(2*s)*(r:ℂ)=(r:ℂ)^(2*s+1):=by
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr0.ne'),Complex.cpow_one]
  have hπ:(π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  rw [←hr]
  field_simp
lemma zQcr {x:ℝ} (hx:0<=x):
    ∑' k:ℕ,(x^k/k.factorial)^2<=Real.exp (2*x):=by
  have hs:=Real.summable_pow_div_factorial x
  have zQ5o:∀ k,(x^k/k.factorial)^2<=Real.exp x*(x^k/k.factorial):=by
    intro k
    have h1:x^k/k.factorial<=Real.exp x:=by
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
      exact hs.le_tsum k (fun j _=>by positivity)
    have h0:0<=x^k/k.factorial:=by positivity
    nlinarith
  calc ∑' k:ℕ,(x^k/k.factorial)^2<=∑' k:ℕ,Real.exp x*(x^k/k.factorial):=
        Summable.tsum_le_tsum zQ5o (Summable.of_nonneg_of_le (fun k=>by positivity) zQ5o (hs.mul_left _))
          (hs.mul_left _)
    _ = Real.exp x*Real.exp x:=by
        rw [tsum_mul_left,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    _=Real.exp (2*x):=by rw [←Real.exp_add];ring_nf
theorem zQgd (c:ℂ):
    ∫ v,Complex.exp (c*(v.re:ℂ)) ∂cg=Complex.exp (c^2/4):=by
  rw [zQ41]
  have hmp:=Complex.volume_preserving_equiv_real_prod.symm
  rw [←hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have e:∀ p:ℝ×ℝ,(Real.exp (-‖Complex.measurableEquivRealProd.symm p‖ ^2)/π)•
      Complex.exp (c*((Complex.measurableEquivRealProd.symm p).re:ℂ))=
        (Complex.exp (-(p.1:ℂ)^2+c*p.1)/(Real.sqrt π:ℂ))*
          ((Real.exp (-p.2^2):ℂ)/(Real.sqrt π:ℂ)):=by
    rintro ⟨x,y⟩
    rw [Complex.measurableEquivRealProd_symm_apply,Complex.real_smul]
    have hn: ‖({ re:=x,im:=y}:ℂ)‖ ^2=x^2+y^2:=by
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_mk];ring
    rw [hn]
    have hsq:(Real.sqrt π:ℂ)*(Real.sqrt π:ℂ)=π:=by
      rw [←Complex.ofReal_mul,Real.mul_self_sqrt Real.pi_pos.le]
    have hpi:(π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsp:(Real.sqrt π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,mul_zero,sub_zero,mul_one,zero_mul,add_zero]
    rw [div_mul_div_comm,hsq]
    push_cast
    rw [show-((x:ℂ)^2+(y:ℂ)^2)=-(x:ℂ)^2+-(y:ℂ)^2 by ring,Complex.exp_add,
      Complex.exp_add]
    field_simp
  refine (integral_congr_ae (Filter.Eventually.of_forall fun p=>e p)).trans ?_
  rw [show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod volume from rfl]
  rw [integral_prod_mul (fun x:ℝ=>Complex.exp (-(x:ℂ)^2+c*x)/(Real.sqrt π:ℂ))
    (fun y:ℝ=>(Real.exp (-y^2):ℂ)/(Real.sqrt π:ℂ)),integral_div,integral_div]
  have h1:∫ x:ℝ,Complex.exp (-(x:ℂ)^2+c*x)=(Real.sqrt π:ℂ)*Complex.exp (c^2/4):=by
    have:=integral_cexp_quadratic (b:=-1) (by simp) c 0
    simp only [neg_mul,one_mul,add_zero,zero_sub] at this
    rw [show (fun x:ℝ=>Complex.exp (-(x:ℂ)^2+c*x))=fun x:ℝ=>Complex.exp (-1*(x:ℂ)^2+c*x+0)
      from funext fun x=>by ring_nf]
    rw [integral_cexp_quadratic (by simp) c 0]
    rw [show (π:ℂ)/ -(-1:ℂ)=π by ring]
    have hsq:(π:ℂ)^(1/2:ℂ)=(Real.sqrt π:ℂ):=by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le,Complex.ofReal_div,Complex.ofReal_one,
        Complex.ofReal_ofNat]
    rw [hsq,show (0:ℂ)-c^2/(4*-1)=c^2/4 by ring]
  have h2:∫ y:ℝ,(Real.exp (-y^2):ℂ)=(Real.sqrt π:ℂ):=by
    have:=integral_gaussian 1
    simp only [neg_mul,one_mul,div_one] at this
    rw [integral_complex_ofReal,this]
  rw [h1,h2]
  have hsp:(Real.sqrt π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
lemma zQcs {s:ℂ} (hs:-1<s.re) (z:ℂ):
    ∫ r in Set.Ioi (0:ℝ),Hrad s z r=
      Complex.Gamma (s+1)*kummerAtOne (s+1) (s^2*((‖z‖ :ℂ)^2)):=by
  set w:ℂ:=s^2*((‖z‖ :ℂ)^2)
  set f:ℕ->ℝ->ℂ:=fun k r=>2*(w^k/((k.factorial:ℂ)^2))*
    ((r:ℂ)^(2*(s+k)+1)*(Real.exp (-r^2):ℂ)) with hf
  have hH:∀ r∈Set.Ioi (0:ℝ),Hrad s z r=∑' k,f k r:=by
    intro r hr
    have hr0:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    unfold Hrad
    rw [←tsum_mul_left]
    congr 1;funext k
    simp only [hf,w]
    rw [show 2*(s+k)+1=(2*s+1)+((2*k:ℕ):ℂ) by push_cast;ring,
      Complex.cpow_add (2*s+1) ((2*k:ℕ):ℂ) hr0,Complex.cpow_natCast]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hH]
  have zQ5o:∀ k,∫ r in Set.Ioi (0:ℝ),f k r=w^k/((k.factorial:ℂ)^2)*Complex.Gamma (s+1+k):=by
    intro k
    simp only [hf]
    rw [integral_const_mul,zQ7x (c:=s+k) (by simp;linarith [Nat.cast_nonneg (α:=ℝ) k])]
    rw [show s+k+1=s+1+k by ring]
    ring
  rw [←zQcp s w hs]
  simp_rw [←zQ5o]
  have hfm:∀ k,Measurable (f k):=fun k=>by simp only [hf];fun_prop
  refine integral_tsum (fun k=>(hfm k).aestronglyMeasurable) ?_
  set a:ℝ:=Real.sqrt ‖w‖
  set σ:ℝ:=s.re
  set g:ℝ->ℝ:=fun r=>2*(r^(2*σ+1)*Real.exp (-r^2))*Real.exp (2*(a*r)) with hg
  have zQnu:IntegrableOn g (Set.Ioi 0):=by
    have zQgu:=integrableOn_rpow_mul_exp_neg_mul_sq (b:=1/2) (by norm_num) (s:=2*σ+1)
      (by simp only [σ];linarith)
    refine (zQgu.const_mul (2*Real.exp (2*a^2))).mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr=>?_)
    have hr0:(0:ℝ)<r:=hr
    simp only [hg,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    have hexp:Real.exp (-r^2)*Real.exp (2*(a*r))<=Real.exp (2*a^2)*Real.exp (-(1/2)*r^2):=by
      rw [←Real.exp_add,<-Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (r-2*a)]
    have hp:0<=r^(2*σ+1):=Real.rpow_nonneg hr0.le _
    nlinarith [mul_le_mul_of_nonneg_left hexp hp]
  have hfin:∫⁻ r in Set.Ioi (0:ℝ),ENNReal.ofReal (g r)≠⊤:=by
    have hnn:0≤ᵐ[volume.restrict (Set.Ioi (0:ℝ))] g:=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr=>by
        have hr0:(0:ℝ)<r:=hr
        have h1:=Real.rpow_nonneg hr0.le (2*σ+1)
        have h2:=Real.exp_pos (-r^2)
        have h3:=Real.exp_pos (2*(a*r))
        simp only [hg,Pi.zero_apply]
        exact mul_nonneg (mul_nonneg zero_le_two (mul_nonneg h1 h2.le)) h3.le)
    exact ((hasFiniteIntegral_iff_ofReal hnn).mp zQnu.2).ne
  rw [←lintegral_tsum (fun k=>(hfm k).enorm.aemeasurable)]
  refine ne_top_of_le_ne_top hfin (setLIntegral_mono' measurableSet_Ioi fun r hr=>?_)
  have hr0:(0:ℝ)<r:=hr
  have zQdb:∀ k, ‖f k r‖ₑ=ENNReal.ofReal (2*(r^(2*σ+1)*Real.exp (-r^2))*
      ((a*r)^k/k.factorial)^2):=by
    intro k
    simp only [hf]
    rw [←ofReal_norm_eq_enorm]
    congr 1
    rw [norm_mul,norm_mul,norm_mul,norm_div,norm_pow,norm_pow,Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hr0,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),Complex.norm_ofNat]
    have ha:a^2= ‖w‖ :=Real.sq_sqrt (norm_nonneg _)
    simp only [Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,Complex.natCast_re,
      Complex.natCast_im,Complex.one_re,zero_mul,sub_zero,σ]
    have hrp:r^(2*(s.re+k)+1)=r^(2*s.re+1)*(r^k)^2:=by
      rw [show 2*(s.re+k)+1=(2*s.re+1)+((2*k:ℕ):ℝ) by push_cast;ring,
        Real.rpow_add hr0,Real.rpow_natCast,pow_mul']
    rw [hrp,<-ha]
    ring
  simp_rw [zQdb]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>by positivity)]
  · apply ENNReal.ofReal_le_ofReal
    rw [tsum_mul_left]
    simp only [hg]
    exact mul_le_mul_of_nonneg_left (zQcr (by positivity)) (by positivity)
  · refine (Summable.mul_left _ ?_)
    exact Summable.of_nonneg_of_le (fun k=>by positivity)
      (fun k=>by
        have h1:(a*r)^k/k.factorial<=Real.exp (a*r):=by
          rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
          exact (Real.summable_pow_div_factorial _).le_tsum k (fun j _=>by positivity)
        have h0:0<=(a*r)^k/k.factorial:=by positivity
        nlinarith:∀ k,((a*r)^k/k.factorial)^2<=Real.exp (a*r)*((a*r)^k/k.factorial))
      ((Real.summable_pow_div_factorial _).mul_left _)
lemma zQ37 {r:ℝ} (hr:0<r) (θ:ℝ): ‖(r:ℂ)*Complex.exp (Complex.I*θ)‖ =r:=by
 rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Complex.norm_exp]
 simp
theorem zQge {s:ℂ} (hs:-1<s.re) (z:ℂ):
    ∫ u,Complex.exp (2*s*(((z*u).re:ℝ):ℂ))*((‖u‖ :ℝ):ℂ)^(2*s) ∂cg=
      Complex.Gamma (s+1)*kummerAtOne (s+1) (s^2*((‖z‖ :ℂ)^2)):=by
  rw [zQ41,<-Complex.integral_comp_polarCoord_symm]
  have zQ3w:polarCoord.target=Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π:=rfl
  rw [zQ3w]
  set H:ℝ×ℝ->ℂ:=fun p=>((p.1*(Real.exp (-p.1^2)/π):ℝ):ℂ)*(p.1:ℂ)^(2*s)*
    Complex.exp ((s*p.1*z)*Complex.exp (Complex.I*p.2)+
      (s*p.1*(starRingEnd ℂ) z)*Complex.exp (-(Complex.I*p.2))) with zQ5p
  have hpt:∀ p∈Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π,
      p.1 •((Real.exp (-‖Complex.polarCoord.symm p‖ ^2)/π)•
        (Complex.exp (2*s*(((z*Complex.polarCoord.symm p).re:ℝ):ℂ))*
          ((‖Complex.polarCoord.symm p‖ :ℝ):ℂ)^(2*s)))=H p:=by
    rintro ⟨r,θ⟩ ⟨hr,-⟩
    have hr0:(0:ℝ)<r:=hr
    rw [zQ5v,zQ37 hr0,zQgc]
    simp only [zQ5p,Complex.real_smul]
    push_cast;ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt]
  have hInt :IntegrableOn H (Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π):=by
    set K:ℝ:= ‖s‖ * ‖z‖
    set g:ℝ->ℝ:=fun r=>Real.exp (2*K^2)/π*(r^(2*s.re+1)*Real.exp (-(1/2)*r^2))
    have hg:IntegrableOn g (Set.Ioi 0):=
      (integrableOn_rpow_mul_exp_neg_mul_sq (b:=1/2) (by norm_num) (s:=2*s.re+1)
        (by linarith)).const_mul _
    haveI:IsFiniteMeasure (volume.restrict (Set.Ioo (-π) π)):=
      ⟨by simp [Real.volume_Ioo]⟩
    have hM:IntegrableOn (fun p:ℝ×ℝ=>g p.1*1) (Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π):=by
      rw [IntegrableOn,show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod volume from rfl,
         <-Measure.prod_restrict]
      exact Integrable.mul_prod hg (integrable_const (1:ℝ))
    refine hM.mono' (by simp only [zQ5p];fun_prop) ?_
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
      (Filter.Eventually.of_forall fun p hp=>?_)
    obtain ⟨hr,-⟩:=hp
    have hr0:(0:ℝ)<p.1:=hr
    simp only [zQ5p,mul_one,g]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos hr0,Complex.norm_exp]
    have hre:(s*p.1*z*Complex.exp (Complex.I*p.2)+
        s*p.1*(starRingEnd ℂ) z*Complex.exp (-(Complex.I*p.2))).re<=2*K*p.1:=by
      refine le_trans (Complex.re_le_norm _) ?_
      refine le_trans (norm_add_le _ _) ?_
      have e1: ‖Complex.exp (Complex.I*p.2)‖ =1:=by rw [Complex.norm_exp];simp
      have e2: ‖Complex.exp (-(Complex.I*p.2))‖ =1:=by rw [Complex.norm_exp];simp
      simp only [norm_mul,e1,e2,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,Complex.norm_conj,
        mul_one,K]
      linarith
    have hexp:Real.exp (-p.1^2)*Real.exp ((s*p.1*z*Complex.exp (Complex.I*p.2)+
        s *p.1*(starRingEnd ℂ) z*Complex.exp (-(Complex.I*p.2))).re)<=
          Real.exp (2*K^2)*Real.exp (-(1/2)*p.1^2):=by
      rw [←Real.exp_add,<-Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (p.1-2*K)]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
    have hp1:0<=p.1^(2*s.re):=Real.rpow_nonneg hr0.le _
    have hp2:p.1^(2*s.re+1)=p.1*p.1^(2*s.re):=by
      rw [Real.rpow_add hr0,Real.rpow_one,mul_comm]
    rw [hp2]
    have hπ:0<π:=Real.pi_pos
    have key:=mul_le_mul_of_nonneg_left hexp (by positivity:(0:ℝ)<=p.1/π*p.1^(2*s.re))
    calc p.1*(Real.exp (-p.1^2)/π)*p.1^(2*s.re)*
          Real.exp ((s*p.1*z*Complex.exp (Complex.I*p.2)+
            s*p.1*(starRingEnd ℂ) z*Complex.exp (-(Complex.I*p.2))).re)
        =p.1/π*p.1^(2*s.re)*(Real.exp (-p.1^2)*Real.exp ((s*p.1*z*Complex.exp (Complex.I*p.2)+
            s*p.1*(starRingEnd ℂ) z*Complex.exp (-(Complex.I*p.2))).re)):=by ring
      _<=p.1/π*p.1^(2*s.re)*(Real.exp (2*K^2)*Real.exp (-(1/2)*p.1^2)):=key
      _=_:=by ring
  rw [show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod volume from rfl,
    setIntegral_prod H hInt]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr=>zQcq s z hr)]
  exact zQcs hs z
lemma zQl8 {z:ℂ} (hz: ‖z‖ <1) (s:ℂ) (w:ℂ× ℂ):
    F s (Xlim z w)=
      (Complex.exp (2*s*(((z*w.1).re:ℝ):ℂ))*((‖w.1‖ :ℝ):ℂ)^(2*s))*
        Complex.exp ((2*s*(dlt z:ℂ))*((w.2.re:ℝ):ℂ))*
          Complex.exp (-(2*s)*(Real.log (1- ‖z‖ ^2):ℂ)):=by
  have ht:=zQ1t hz
  by_cases h1:w.1=0
  · have hX:Xlim z w=0:=by simp [Xlim,h1]
    rw [hX]
    by_cases hs:s=0
    · subst hs;simp [F,h1]
    · rw [zQ7i hs]
      simp [h1,Complex.zero_cpow (mul_ne_zero two_ne_zero hs)]
  · have hpos:0< ‖Xlim z w‖ :=by
      rw [zQ7w hz]
      exact div_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr h1)) ht
    have hn1:0< ‖w.1‖ :=norm_pos_iff.mpr h1
    unfold F
    change ((‖Xlim z w‖ :ℂ))^(2*s)=_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn1.ne'),
       <-Complex.ofReal_log hpos.le,<-Complex.ofReal_log hn1.le,zQ7w hz,
      Real.log_div (by positivity) ht.ne',Real.log_mul (Real.exp_pos _).ne' hn1.ne',Real.log_exp]
    rw [←Complex.exp_add,<-Complex.exp_add,<-Complex.exp_add]
    congr 1
    push_cast
    ring
theorem zQe0 {z:ℂ} (hz: ‖z‖ <1) {s:ℂ} (hs:-1<s.re):
    ∫ w,F s (Xlim z w) ∂gam=
      Complex.exp (-(s^2*((‖z‖ :ℂ)^2)))*Complex.Gamma (s+1)/
        Complex.cpow (1-(‖z‖ :ℂ)^2) (s^2+2*s)*kummerAtOne (s+1) (s^2*((‖z‖ :ℂ)^2)):=by
  simp_rw [zQl8 hz s]
  have zQ1w:=integral_prod_mul (μ:=cg) (ν:=cg)
    (fun u:ℂ=>Complex.exp (2*s*(((z*u).re:ℝ):ℂ))*((‖u‖ :ℝ):ℂ)^(2*s))
    (fun v:ℂ=>Complex.exp ((2*s*(dlt z:ℂ))*((v.re:ℝ):ℂ)))
  rw [integral_mul_const,gam,zQ1w,zQge hs z,zQgd]
  have ht:=zQ1t hz
  have hcp:Complex.cpow (1-(‖z‖ :ℂ)^2) (s^2+2*s)=
      Complex.exp ((Real.log (1- ‖z‖ ^2):ℂ)*(s^2+2*s)):=by
    rw [show (1-(‖z‖ :ℂ)^2)=((1- ‖z‖ ^2:ℝ):ℂ) by push_cast;ring]
    rw [show Complex.cpow ((1- ‖z‖ ^2:ℝ):ℂ) (s^2+2*s)=((1- ‖z‖ ^2:ℝ):ℂ)^(s^2+2*s) from rfl,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),<-Complex.ofReal_log ht.le]
  rw [hcp]
  have hd:((dlt z:ℂ))^2=((-Real.log (1- ‖z‖ ^2)- ‖z‖ ^2:ℝ):ℂ):=by
    rw [←Complex.ofReal_pow,zQhv hz]
  have hE:Complex.exp ((2*s*(dlt z:ℂ))^2/4)*
      Complex.exp (-(2*s)*(Real.log (1- ‖z‖ ^2):ℂ))=
      Complex.exp (-(s^2*((‖z‖ :ℂ)^2)))/
        Complex.exp ((Real.log (1- ‖z‖ ^2):ℂ)*(s^2+2*s)):=by
    rw [←Complex.exp_sub,<-Complex.exp_add]
    congr 1
    rw [show (2*s*(dlt z:ℂ))^2/4=s^2*((dlt z:ℂ))^2 by ring,hd]
    push_cast
    ring
  rw [mul_assoc (Complex.Gamma (s+1)*kummerAtOne (s+1) (s^2*((‖z‖ :ℂ)^2))),hE]
  ring
lemma zQ4c {f:ℂ->ℝ} (hf:AEStronglyMeasurable f volume) {g:ℝ->ℝ}
    (hgm:Measurable g)
    (hg:IntegrableOn (fun r=>r*g r) (Set.Ioi 0)) (hfg:∀ u:ℂ,u≠0-> ‖f u‖ <=g ‖u‖):
    Integrable f volume:=by
  refine ⟨hf,?_⟩
  unfold HasFiniteIntegral
  rw [←Complex.lintegral_comp_polarCoord_symm]
  have zQ3w:polarCoord.target=Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π:=rfl
  rw [zQ3w]
  have hb:∀ p∈Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π,
      ENNReal.ofReal p.1• ‖f (Complex.polarCoord.symm p)‖ₑ<=ENNReal.ofReal (p.1*g p.1):=by
    rintro ⟨r,θ⟩ ⟨hr,-⟩
    have hr0:(0:ℝ)<r:=hr
    have hn: ‖Complex.polarCoord.symm (r,θ)‖ =r:=by rw [zQ5v,zQ37 hr0]
    have hne:Complex.polarCoord.symm (r,θ)≠0:=by
      intro h;rw [h,norm_zero] at hn;linarith
    have h1:=hfg _ hne
    rw [hn] at h1
    rw [smul_eq_mul,<-ofReal_norm_eq_enorm,<-ENNReal.ofReal_mul hr0.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 hr0.le)
  refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) hb) ?_
  rw [show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod volume from rfl,
     <-Measure.prod_restrict,lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun r=>?_) hg.2
  rw [←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (Real.norm_eq_abs _).ge)
lemma zQ38 (a:ℂ) {q:ℝ} (hq:-2<q):
    Integrable (fun u:ℂ=>Real.exp ((a*u).re)* ‖u‖ ^q) cg:=by
  rw [cg,integrable_withDensity_iff_integrable_smul zQ63]
  simp only [NNReal.smul_def,smul_eq_mul,zQfo]
  set K:ℝ:= ‖a‖ with hK
  set g:ℝ->ℝ:=fun r=>Real.exp (K^2)/π*(r^q*Real.exp (-(1/2)*r^2)) with hg
  have zQ28:Measurable fun u:ℂ=>Real.exp (-‖u‖ ^2)/π*(Real.exp ((a*u).re)* ‖u‖ ^q):=by
    fun_prop
  have hgm:Measurable g:=by simp only [hg];fun_prop
  refine zQ4c (g:=g) zQ28.aestronglyMeasurable hgm ?_ ?_
  · have h:=(integrableOn_rpow_mul_exp_neg_mul_sq (b:=1/2) (by norm_num) (s:=q+1)
      (by linarith)).const_mul (Real.exp (K^2)/π)
    refine IntegrableOn.congr_fun h (fun r hr=>?_) measurableSet_Ioi
    have hr0:(0:ℝ)<r:=hr
    simp only [hg]
    rw [Real.rpow_add hr0,Real.rpow_one];ring
  · intro u hu
    have hn:0< ‖u‖ :=norm_pos_iff.mpr hu
    simp only [Real.norm_eq_abs,hg]
    rw [abs_of_nonneg (by positivity)]
    have hre:(a*u).re<=K* ‖u‖ :=by
      calc (a*u).re<= ‖a*u‖ :=Complex.re_le_norm _
        _=K* ‖u‖ :=by rw [norm_mul]
    have hexp:Real.exp (-‖u‖ ^2)*Real.exp ((a*u).re)<=
        Real.exp (K^2)*Real.exp (-(1/2)* ‖u‖ ^2):=by
      rw [←Real.exp_add,<-Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (‖u‖ -K),sq_nonneg K]
    have hp:0<= ‖u‖ ^q:=Real.rpow_nonneg hn.le _
    have hπ:0<π:=Real.pi_pos
    calc Real.exp (-‖u‖ ^2)/π*(Real.exp ((a*u).re)* ‖u‖ ^q)
        =(Real.exp (-‖u‖ ^2)*Real.exp ((a*u).re))*(‖u‖ ^q/π):=by ring
      _ ≤ (Real.exp (K^2)*Real.exp (-(1/2)* ‖u‖ ^2))*(‖u‖ ^q/π):=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _=Real.exp (K^2)/π*(‖u‖ ^q*Real.exp (-(1/2)* ‖u‖ ^2)):=by ring
lemma zQbq {z:ℂ} (hz: ‖z‖ <1) (q:ℝ) (w:ℂ× ℂ):
    ‖Xlim z w‖ ^q=(1- ‖z‖ ^2)^(-q)*
      ((Real.exp (((q:ℂ)*z*w.1).re)* ‖w.1‖ ^q)*
        (Real.exp ((((q*dlt z:ℝ):ℂ)*w.2).re)* ‖w.2‖ ^(0:ℝ))):=by
  have ht:=zQ1t hz
  rw [zQ7w hz,Real.div_rpow (by positivity) ht.le,Real.mul_rpow (by positivity) (norm_nonneg _),
     <-Real.exp_mul,Real.rpow_zero,Real.rpow_neg ht.le,mul_one]
  have e1:((q:ℂ)*z*w.1).re=q*(z*w.1).re:=by
    rw [mul_assoc,Complex.re_ofReal_mul]
  have e2:((((q*dlt z:ℝ):ℂ))*w.2).re=q*(dlt z*w.2.re):=by
    rw [Complex.re_ofReal_mul];ring
  rw [e1,e2,div_eq_inv_mul]
  congr 1
  rw [show ((z*w.1).re+dlt z*w.2.re)*q=q*(z*w.1).re+q*(dlt z*w.2.re) by ring,
    Real.exp_add]
  ring
theorem zQa0 {z:ℂ} (hz: ‖z‖ <1) {q:ℝ} (hq:-2<q):
 Integrable (fun w:ℂ× ℂ=> ‖Xlim z w‖ ^q) gam:=by
 have h:=((zQ38 ((q:ℂ)*z) hq).mul_prod
  (zQ38 (((q*dlt z:ℝ)):ℂ) (q:=0) (by norm_num))).const_mul
   ((1- ‖z‖ ^2)^(-q))
 simp_rw [zQbq hz q]
 unfold gam
 exact h
end OMA.P_arxiv_2409_03687
end
section
open Filter MeasureTheory Complex
open scoped Topology Real NNReal ENNReal Nat
namespace OMA.P_arxiv_2409_03687
lemma zQgf (r θ:ℝ):
 (starRingEnd ℂ) ((r:ℂ)*Complex.exp (Complex.I*θ))=(r:ℂ)*Complex.exp (-(Complex.I*θ)):=by
 rw [map_mul,Complex.conj_ofReal]
 have hc:(starRingEnd ℂ) (Complex.exp (Complex.I*θ))=Complex.exp (-(Complex.I*θ)):=by
  rw [←Complex.exp_conj];congr 1;simp [Complex.conj_ofReal]
 rw [hc]
theorem zQc7 (a b:ℕ):
    ∫ w,w^a*(starRingEnd ℂ) w^b ∂cg=if a=b then (a.factorial:ℂ) else 0:=by
  rw [zQ41,<-Complex.integral_comp_polarCoord_symm]
  have zQ3w:polarCoord.target=Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π:=rfl
  rw [zQ3w]
  set H:ℝ×ℝ->ℂ:=fun p=>((p.1^(a+b+1)*(Real.exp (-p.1^2)/π):ℝ):ℂ)*
    Complex.exp ((((a:ℤ)-b:ℤ):ℂ)*Complex.I*p.2) with zQ5p
  have hpt:∀ p∈Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π,
      p.1•((Real.exp (-‖Complex.polarCoord.symm p‖ ^2)/π)•
        (Complex.polarCoord.symm p^a*(starRingEnd ℂ) (Complex.polarCoord.symm p)^b))=H p:=by
    rintro ⟨r,θ⟩ ⟨hr,-⟩
    have hr0:(0:ℝ)<r:=hr
    rw [zQ5v,zQ37 hr0,zQgf]
    simp only [zQ5p,Complex.real_smul]
    rw [mul_pow,mul_pow,<-Complex.exp_nat_mul,<-Complex.exp_nat_mul]
    have e:Complex.exp (((a:ℕ):ℂ)*(Complex.I*θ))*Complex.exp (((b:ℕ):ℂ)*-(Complex.I*θ))=
        Complex.exp ((((a:ℤ)-b:ℤ):ℂ)*Complex.I*θ):=by
      rw [←Complex.exp_add];congr 1;push_cast;ring
    rw [←e]
    push_cast
    ring
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt]
  have hInt:IntegrableOn H (Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π):=by
    set g:ℝ->ℝ:=fun r=>(1/π)*(r^((a+b+1:ℕ):ℝ)*Real.exp (-1*r^2)) with hg
    have hgI:IntegrableOn g (Set.Ioi 0):=
      (integrableOn_rpow_mul_exp_neg_mul_sq (b:=1) (by norm_num) (s:=((a+b+1:ℕ):ℝ))
        (by have:=(Nat.cast_nonneg (α:=ℝ) (a+b+1));linarith)).const_mul _
    haveI:IsFiniteMeasure (volume.restrict (Set.Ioo (-π) π)):=
      ⟨by simp [Real.volume_Ioo]⟩
    have hM:IntegrableOn (fun p:ℝ×ℝ=>g p.1*1) (Set.Ioi (0:ℝ)×ˢ Set.Ioo (-π) π):=by
      rw [IntegrableOn,show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod volume from rfl,
         <-Measure.prod_restrict]
      exact Integrable.mul_prod hgI (integrable_const (1:ℝ))
    refine hM.mono' (by simp only [zQ5p];fun_prop) ?_
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).mpr
      (Filter.Eventually.of_forall fun p hp=>?_)
    obtain ⟨hr,-⟩:=hp
    have hr0:(0:ℝ)<p.1:=hr
    simp only [zQ5p,mul_one,hg]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have e1: ‖Complex.exp ((((a:ℤ)-b:ℤ):ℂ)*Complex.I*p.2)‖ =1:=by
      rw [show ((((a:ℤ)-b:ℤ):ℂ)*Complex.I*p.2)=(((((a:ℤ)-b:ℤ):ℝ)*p.2:ℝ):ℂ)*Complex.I by
        push_cast;ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [e1,mul_one,Real.rpow_natCast]
    apply le_of_eq
    ring_nf
  rw [show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod volume from rfl,
    setIntegral_prod H hInt]
  have zQen:∀ r:ℝ,∫ θ in Set.Ioo (-π) π,H (r,θ)=
      ((r^(a+b+1)*(Real.exp (-r^2)/π):ℝ):ℂ)*
        (if (a:ℤ)-b=0 then (2*π:ℂ) else 0):=by
    intro r
    simp only [zQ5p]
    rw [integral_const_mul,zQ3l]
    split_ifs<;>simp
  simp_rw [zQen]
  by_cases hab:a=b
  · subst hab
    simp only [sub_self,if_true]
    have hrad:=zQ7x (c:=(a:ℂ))
      (by simp only [Complex.natCast_re];linarith [(Nat.cast_nonneg a:(0:ℝ)<=a)])
    have e2:∀ r∈Set.Ioi (0:ℝ),((r^(a+a+1)*(Real.exp (-r^2)/π):ℝ):ℂ)*(2*π)=
        (2:ℂ)*((r:ℂ)^(2*(a:ℂ)+1)*(Real.exp (-r^2):ℂ)):=by
      intro r hr
      have hr0:(0:ℝ)<r:=hr
      have hπ:(π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [show (2*(a:ℂ)+1)=(((2*a+1:ℕ)):ℂ) by push_cast;ring,Complex.cpow_natCast]
      push_cast
      field_simp
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi e2,integral_const_mul,hrad,
      Complex.Gamma_nat_eq_factorial]
    ring
  · have hk:((a:ℤ)-b)≠0:=by omega
    simp only [hk,if_false,mul_zero,integral_zero,if_neg hab]
lemma zQ31 (a b:ℕ):
 Integrable (fun w:ℂ=>w^a*(starRingEnd ℂ) w^b) cg:=by
 have hint:=zQ38 0 (q:=((a+b:ℕ):ℝ))
  (by have:=(Nat.cast_nonneg (α:=ℝ) (a+b));linarith)
 refine hint.mono' ((continuous_pow a).mul (Complex.continuous_conj.pow b)).aestronglyMeasurable
  (Filter.Eventually.of_forall fun w=>?_)
 apply le_of_eq
 rw [norm_mul,norm_pow,norm_pow,Complex.norm_conj,<-pow_add,zero_mul,Complex.zero_re,
  Real.exp_zero,one_mul,Real.rpow_natCast]
theorem zQ6h (c:ℂ):
    ∫ w,Complex.exp ((((c*w).re:ℝ):ℂ)*Complex.I) ∂cg=Complex.exp (-((‖c‖ ^2/4:ℝ):ℂ)):=by
  rw [zQ41]
  have hmp:=Complex.volume_preserving_equiv_real_prod.symm
  rw [←hmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have hsq:(Real.sqrt π:ℂ)*(Real.sqrt π:ℂ)=π:=by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt Real.pi_pos.le]
  have hsp:(Real.sqrt π:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have e:∀ p:ℝ×ℝ,(Real.exp (-‖Complex.measurableEquivRealProd.symm p‖ ^2)/π)•
      Complex.exp ((((c*Complex.measurableEquivRealProd.symm p).re:ℝ):ℂ)*Complex.I)=
        (Complex.exp (-1*(p.1:ℂ)^2+(c.re*Complex.I)*p.1+0)/(Real.sqrt π:ℂ))*
          (Complex.exp (-1*(p.2:ℂ)^2+(-c.im*Complex.I)*p.2+0)/(Real.sqrt π:ℂ)):=by
    rintro ⟨x,y⟩
    rw [Complex.measurableEquivRealProd_symm_apply,Complex.real_smul]
    have hn: ‖({ re:=x,im:=y}:ℂ)‖ ^2=x^2+y^2:=by
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_mk];ring
    have hre:(c*({ re:=x,im:=y}:ℂ)).re=c.re*x-c.im*y:=by
      simp [Complex.mul_re]
    have hL:((Real.exp (-(x^2+y^2))/π:ℝ):ℂ)*
        Complex.exp (((c.re*x-c.im*y:ℝ):ℂ)*Complex.I)=
        Complex.exp (-(x:ℂ)^2-(y:ℂ)^2+((c.re:ℂ)*x-(c.im:ℂ)*y)*Complex.I)/π:=by
      push_cast
      rw [div_mul_eq_mul_div,<-Complex.exp_add]
      congr 2
      ring
    have hR:(Complex.exp (-1*(x:ℂ)^2+(c.re*Complex.I)*x+0)/(Real.sqrt π:ℂ))*
        (Complex.exp (-1*(y:ℂ)^2+(-c.im*Complex.I)*y+0)/(Real.sqrt π:ℂ))=
        Complex.exp (-(x:ℂ)^2-(y:ℂ)^2+((c.re:ℂ)*x-(c.im:ℂ)*y)*Complex.I)/π:=by
      rw [div_mul_div_comm,hsq,<-Complex.exp_add]
      congr 2
      ring
    rw [hn,hre,hL,hR]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun p=>e p)).trans ?_
  rw [show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod volume from rfl]
  rw [integral_prod_mul
    (fun x:ℝ=>Complex.exp (-1*(x:ℂ)^2+(c.re*Complex.I)*x+0)/(Real.sqrt π:ℂ))
    (fun y:ℝ=>Complex.exp (-1*(y:ℂ)^2+(-c.im*Complex.I)*y+0)/(Real.sqrt π:ℂ)),
    integral_div,integral_div,integral_cexp_quadratic (by simp),integral_cexp_quadratic (by simp)]
  have hsq':(π:ℂ)^(1/2:ℂ)=(Real.sqrt π:ℂ):=by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat]
  rw [show (π:ℂ)/ -(-1:ℂ)=π by ring,hsq']
  field_simp
  rw [←Complex.exp_add]
  congr 1
  have hn: ‖c‖ ^2=c.re^2+c.im^2:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring
  rw [hn]
  push_cast
  linear_combination ((c.re:ℂ)^2+(c.im:ℂ)^2)/4*Complex.I_sq
end OMA.P_arxiv_2409_03687
end
section
open intervalIntegral
namespace OMA.Ty
noncomputable def P (M:ℕ) (x:ℝ):ℂ:=
 ∑ m∈Finset.range M,((x:ℂ)*Complex.I)^m/(m.factorial:ℂ)
noncomputable def R (M:ℕ) (x:ℝ):ℂ:=Complex.exp (x*Complex.I)-P M x
lemma hasDerivAt_term (M:ℕ) (x:ℝ):
    HasDerivAt (fun y:ℝ=>((y:ℂ)*Complex.I)^(M+1)/((M+1).factorial:ℂ))
      (Complex.I*(((x:ℂ)*Complex.I)^M/(M.factorial:ℂ))) x:=by
  have hf:(M.factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos M).ne'
  have hM:((M:ℂ)+1)≠0:=by exact_mod_cast (Nat.succ_ne_zero M)
  have e:(fun y:ℝ=>((y:ℂ)*Complex.I)^(M+1)/((M+1).factorial:ℂ))=
      fun y:ℝ=>(Complex.I^(M+1)/((M+1).factorial:ℂ))*(y:ℂ)^(M+1):=by
    funext y;rw [mul_pow];ring
  rw [e]
  refine ((hasDerivAt_pow (M+1) (x:ℂ)).const_mul
    (Complex.I^(M+1)/((M+1).factorial:ℂ))).comp_ofReal.congr_deriv ?_
  simp only [Nat.add_sub_cancel]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring
lemma zQe1 (M:ℕ) (x:ℝ):HasDerivAt (P (M+1)) (Complex.I*P M x) x:=by
 induction M with
 | zero=>
   have:P 1=fun _=>1:=by funext y;simp [P]
   rw [this]
   simpa [P] using hasDerivAt_const x (1:ℂ)
 | succ M ih=>
   have e:P (M+2)=fun y=>P (M+1) y+((y:ℂ)*Complex.I)^(M+1)/((M+1).factorial:ℂ):=by
      funext y;unfold P;rw [Finset.sum_range_succ]
   rw [e]
   refine (ih.add (hasDerivAt_term M x)).congr_deriv ?_
   unfold P
   rw [Finset.sum_range_succ,mul_add]
lemma zQe2 (M:ℕ) (x:ℝ):HasDerivAt (R (M+1)) (Complex.I*R M x) x:=by
 have h1:HasDerivAt (fun y:ℝ=>Complex.exp (y*Complex.I)) (Complex.exp (x*Complex.I)*Complex.I) x:=by
  have:=(((hasDerivAt_id (x:ℂ)).mul_const Complex.I).cexp).comp_ofReal
  simpa using this
 have e:R (M+1)=fun y:ℝ=>Complex.exp ((y:ℂ)*Complex.I)-P (M+1) y:=by
  funext y;rfl
 rw [e]
 refine (h1.sub (zQe1 M x)).congr_deriv ?_
 unfold R;ring
lemma zQe3 (M:ℕ):Continuous (R M):=by
 unfold R P
 fun_prop
lemma zQe4 (M:ℕ):R (M+1) 0=0:=by
 simp only [R,P,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
 rw [Finset.sum_range_succ']
 simp
lemma zQ2f:∀ (M:ℕ) (x:ℝ),0<=x-> ‖R M x‖ <=x^M/M.factorial
  | 0,x,_=>by
    simp only [R,P,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,Nat.factorial_zero,
      Nat.cast_one,div_one]
    exact (Complex.norm_exp_ofReal_mul_I x).le
  | M + 1,x,hx=>by
    have hint:R (M+1) x=∫ s in (0:ℝ)..x,Complex.I*R M s:=by
      rw [integral_eq_sub_of_hasDerivAt (fun s _=>zQe2 M s)
        ((continuous_const.mul (zQe3 M)).intervalIntegrable _ _),zQe4,sub_zero]
    rw [hint]
    have hb:∀ s∈Set.Ioc (0:ℝ) x, ‖Complex.I*R M s‖ <=s^M/M.factorial:=by
      intro s hs
      rw [norm_mul,Complex.norm_I,one_mul]
      exact zQ2f M s hs.1.le
    calc ‖∫ s in (0:ℝ)..x,Complex.I*R M s‖ <=∫ s in (0:ℝ)..x,s^M/M.factorial:=
          norm_integral_le_of_norm_le hx (Filter.Eventually.of_forall fun s hs=>hb s hs)
            (((continuous_pow M).div_const _).intervalIntegrable _ _)
      _ = x^(M+1)/(M+1).factorial:=by
          rw [intervalIntegral.integral_div,integral_pow,Nat.factorial_succ]
          push_cast
          have hf:(M.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_pos M).ne'
          field_simp
          ring
lemma zQmx (M:ℕ) (x:ℝ):R M (-x)=(starRingEnd ℂ) (R M x):=by
 simp only [R,P,map_sub,map_sum,map_div₀,map_pow,map_mul,Complex.conj_ofReal,Complex.conj_I,
  map_natCast,Complex.ofReal_neg]
 congr 1
 · rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I];ring_nf
 · refine Finset.sum_congr rfl fun m _=>?_
   ring
theorem zQc8 (M:ℕ) (x:ℝ): ‖R M x‖ <= |x| ^M/M.factorial:=by
 rcases le_total 0 x with hx | hx
 · rw [abs_of_nonneg hx];exact zQ2f M x hx
 · have:=zQ2f M (-x) (by linarith)
   rw [zQmx,Complex.norm_conj] at this
   rw [abs_of_nonpos hx];exact this
end OMA.Ty
end
section
open MeasureTheory Filter
open scoped Nat
namespace OMA.CL
variable {K:ℕ}
noncomputable def zQ20 (a b:Fin K->ℕ) (t:Fin K->ℂ):ℂ:=
 ∏ j,t j^a j*(starRingEnd ℂ) (t j)^b j
def wdeg (a:Fin K->ℕ):ℕ:=∑ j:Fin K,((j:ℕ)+1)*a j
noncomputable def lin (d:Fin K->ℂ) (t:Fin K->ℂ):ℝ:=(∑ j,d j*t j).re
def zQgg (n:ℕ) (ν₁ ν₂:Measure (Fin K->ℂ)):Prop:=
 ∀ a b:Fin K->ℕ,wdeg a<=n->wdeg b<=n->∫ t,zQ20 a b t ∂ν₁=∫ t,zQ20 a b t ∂ν₂
def zQ1u (ν:Measure (Fin K->ℂ)):Prop:=∀ a b:Fin K->ℕ,Integrable (zQ20 a b) ν
noncomputable def xv (d:Fin K->ℂ) (t:Fin K->ℂ) (v:Fin K×Bool):ℂ:=
 if v.2 then (starRingEnd ℂ) (d v.1*t v.1) else d v.1*t v.1
noncomputable def cv (d:Fin K->ℂ) (v:Fin K×Bool):ℂ:=
 if v.2 then (starRingEnd ℂ) (d v.1) else d v.1
noncomputable def yv (t:Fin K->ℂ) (v:Fin K×Bool):ℂ:=
 if v.2 then (starRingEnd ℂ) (t v.1) else t v.1
lemma zQmy (d t:Fin K->ℂ) (v:Fin K×Bool):xv d t v=cv d v*yv t v:=by
 unfold xv cv yv
 split_ifs<;>simp [map_mul]
def cnt {m:ℕ} (w:Fin m->Fin K×Bool) (β:Bool) (j:Fin K):ℕ:=
 (Finset.univ.filter fun s=>w s=(j,β)).card
lemma zQl9 (d t:Fin K->ℂ):((lin d t:ℝ):ℂ)=∑ v:Fin K×Bool,xv d t v/2:=by
 rw [Fintype.sum_prod_type,lin,Complex.re_eq_add_conj,map_sum,<-Finset.sum_add_distrib,
  Finset.sum_div]
 refine Finset.sum_congr rfl fun j _=>?_
 rw [Fintype.sum_bool]
 simp only [xv,if_true,Bool.false_eq_true,if_false]
 ring
lemma zQkl {m:ℕ} (w:Fin m->Fin K×Bool) (t:Fin K->ℂ):
    ∏ s,yv t (w s)=zQ20 (cnt w false) (cnt w true) t:=by
  classical
  rw [←Finset.prod_fiberwise Finset.univ w (fun s=>yv t (w s))]
  have h1:∀ v:Fin K×Bool,∏ s∈Finset.univ.filter (fun s=>w s=v),yv t (w s)=
      yv t v^(Finset.univ.filter fun s=>w s=v).card:=by
    intro v
    have:∀ s∈Finset.univ.filter (fun s=>w s=v),yv t (w s)=yv t v:=
      fun s hs=>by rw [(Finset.mem_filter.mp hs).2]
    rw [Finset.prod_congr rfl this,Finset.prod_const]
  simp_rw [h1]
  rw [Fintype.prod_prod_type]
  unfold zQ20 cnt
  refine Finset.prod_congr rfl fun j _=>?_
  rw [Fintype.prod_bool]
  simp only [yv,if_true,if_false,Bool.false_eq_true]
  ring
lemma zQfp (d t:Fin K->ℂ) (m:ℕ):
 ((lin d t:ℝ):ℂ)^m=∑ w:Fin m->Fin K×Bool,
      ((2:ℂ)⁻¹^m*∏ s,cv d (w s))*zQ20 (cnt w false) (cnt w true) t:=by
 rw [zQl9,<-Fin.prod_const,Finset.prod_univ_sum,Fintype.piFinset_univ]
 refine Finset.sum_congr rfl fun w _=>?_
 rw [←zQkl w t]
 simp_rw [zQmy,div_eq_mul_inv]
 rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
  Fintype.card_fin]
 ring
lemma zQgh {m:ℕ} (w:Fin m->Fin K×Bool) (β:Bool):∑ j,cnt w β j<=m:=by
 classical
 have h:=Finset.card_eq_sum_card_fiberwise (s:=(Finset.univ:Finset (Fin m)))
  (t:=(Finset.univ:Finset (Fin K×Bool))) (f:=w) (fun _ _=>Finset.mem_univ _)
 rw [Finset.card_univ,Fintype.card_fin] at h
 refine le_of_le_of_eq ?_ h.symm
 rw [Fintype.sum_prod_type]
 unfold cnt
 refine Finset.sum_le_sum fun j _=>?_
 rw [Fintype.sum_bool]
 cases β
 · exact Nat.le_add_left _ _
 · exact Nat.le_add_right _ _
lemma zQ99 {m:ℕ} (w:Fin m->Fin K×Bool) (β:Bool):wdeg (cnt w β)<=K*m:=by
 unfold wdeg
 calc ∑ j:Fin K,((j:ℕ)+1)*cnt w β j<=∑ j:Fin K,K*cnt w β j:=
       Finset.sum_le_sum fun j _=>Nat.mul_le_mul_right _ j.isLt
  _=K*∑ j,cnt w β j:=by rw [Finset.mul_sum]
  _<=K*m:=Nat.mul_le_mul_left _ (zQgh w β)
lemma zQ7z {ν:Measure (Fin K->ℂ)} (hν:zQ1u ν) (d:Fin K->ℂ) (m:ℕ):
 Integrable (fun t=>((lin d t:ℝ):ℂ)^m) ν:=by
 simp_rw [zQfp]
 exact integrable_finset_sum _ fun w _=>(hν _ _).const_mul _
lemma zQ15 {ν:Measure (Fin K->ℂ)} (hν:zQ1u ν) (d:Fin K->ℂ) (m:ℕ):
 Integrable (fun t=>lin d t^m) ν:=by
 have h:=(zQ7z hν d m).re
 simpa [←Complex.ofReal_pow] using h
theorem zQc9 {n:ℕ} {ν₁ ν₂:Measure (Fin K->ℂ)} (h:zQgg n ν₁ ν₂) (h₁:zQ1u ν₁)
 (h₂:zQ1u ν₂) (d:Fin K->ℂ) {m:ℕ} (hm:K*m<=n):
 ∫ t,lin d t^m ∂ν₁=∫ t,lin d t^m ∂ν₂:=by
 apply Complex.ofReal_injective
 rw [←integral_complex_ofReal,<-integral_complex_ofReal]
 simp_rw [Complex.ofReal_pow,zQfp]
 rw [integral_finset_sum _ fun w _=>(h₁ _ _).const_mul _,
  integral_finset_sum _ fun w _=>(h₂ _ _).const_mul _]
 refine Finset.sum_congr rfl fun w _=>?_
 rw [integral_const_mul,integral_const_mul,
  h _ _ ((zQ99 w false).trans hm) ((zQ99 w true).trans hm)]
lemma zQbr (M:ℕ) (x:ℝ):
 Complex.exp ((x:ℂ)*Complex.I)=OMA.Ty.P M x+OMA.Ty.R M x:=by
 simp [OMA.Ty.R]
lemma P_eq (M:ℕ) (x:ℝ):OMA.Ty.P M x=
 ∑ m∈Finset.range M,(Complex.I^m/(m !:ℂ))*((x^m:ℝ):ℂ):=by
 unfold OMA.Ty.P
 refine Finset.sum_congr rfl fun m _=>?_
 push_cast
 ring
theorem zQct {n r:ℕ} {ν₁ ν₂:Measure (Fin K->ℂ)} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (h:zQgg n ν₁ ν₂) (h₁:zQ1u ν₁) (h₂:zQ1u ν₂)
    (d:Fin K->ℂ) (hr:K*(2*r)<=n):
    ‖∫ t,Complex.exp ((lin d t:ℂ)*Complex.I) ∂ν₁-∫ t,Complex.exp ((lin d t:ℂ)*Complex.I) ∂ν₂‖ <=
      2*(∫ t,lin d t^(2*r) ∂ν₂)/(2*r)!:=by
  set M:=2*r with hM
  have zQk5:∀ {ν:Measure (Fin K->ℂ)},zQ1u ν->Integrable (fun t=>OMA.Ty.P M (lin d t)) ν:=by
    intro ν hν
    simp_rw [P_eq]
    exact integrable_finset_sum _ fun m _=>
      ((zQ15 hν d m).ofReal).const_mul _
  have zQif:∀ ν:Measure (Fin K->ℂ),AEStronglyMeasurable
      (fun t=>Complex.exp ((lin d t:ℂ)*Complex.I)) ν:=by
    intro ν
    unfold lin
    exact (by fun_prop:Continuous fun t:Fin K->ℂ=>
      Complex.exp ((((∑ j,d j*t j).re:ℝ):ℂ)*Complex.I)).aestronglyMeasurable
  have zQji:∀ (ν:Measure (Fin K->ℂ)) [IsProbabilityMeasure ν],
      Integrable (fun t=>Complex.exp ((lin d t:ℂ)*Complex.I)) ν:=by
    intro ν _
    exact Integrable.of_bound (zQif ν) 1 (Filter.Eventually.of_forall fun t=>
      (Complex.norm_exp_ofReal_mul_I _).le)
  have zQk6:∀ (ν:Measure (Fin K->ℂ)) [IsProbabilityMeasure ν],zQ1u ν->
      Integrable (fun t=>OMA.Ty.R M (lin d t)) ν:=by
    intro ν _ hν
    have:=(zQji ν).sub (zQk5 hν)
    refine this.congr (Filter.Eventually.of_forall fun t=>?_)
    simp [OMA.Ty.R]
  have hPeq:∫ t,OMA.Ty.P M (lin d t) ∂ν₁=∫ t,OMA.Ty.P M (lin d t) ∂ν₂:=by
    simp_rw [P_eq]
    rw [integral_finset_sum _ fun m _=>((zQ15 h₁ d m).ofReal).const_mul _,
      integral_finset_sum _ fun m _=>((zQ15 h₂ d m).ofReal).const_mul _]
    refine Finset.sum_congr rfl fun m hm=>?_
    rw [integral_const_mul,integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,
      zQc9 h h₁ h₂ d (le_trans (Nat.mul_le_mul_left _ (Finset.mem_range.mp hm).le) hr)]
  have zQft :∀ (ν:Measure (Fin K->ℂ)) [IsProbabilityMeasure ν],zQ1u ν->
      ‖∫ t,OMA.Ty.R M (lin d t) ∂ν‖ <=(∫ t,lin d t^M ∂ν)/M !:=by
    intro ν _ hν
    calc ‖∫ t,OMA.Ty.R M (lin d t) ∂ν‖ <=∫ t, ‖OMA.Ty.R M (lin d t)‖ ∂ν:=norm_integral_le_integral_norm _
      _ ≤ ∫ t,lin d t^M/M ! ∂ν:=by
          refine integral_mono (zQk6 ν hν).norm ((zQ15 hν d M).div_const _)
            fun t=>?_
          have:=OMA.Ty.zQc8 M (lin d t)
          rwa [hM,pow_mul,sq_abs,<-pow_mul] at this
      _=(∫ t,lin d t^M ∂ν)/M !:=integral_div _ _
  have hMeq:∫ t,lin d t^M ∂ν₁=∫ t,lin d t^M ∂ν₂:=zQc9 h h₁ h₂ d hr
  have e1:∀ (ν:Measure (Fin K->ℂ)) [IsProbabilityMeasure ν],zQ1u ν->
      ∫ t,Complex.exp ((lin d t:ℂ)*Complex.I) ∂ν=
        ∫ t,OMA.Ty.P M (lin d t) ∂ν+∫ t,OMA.Ty.R M (lin d t) ∂ν:=by
    intro ν _ hν
    rw [←integral_add (zQk5 hν) (zQk6 ν hν)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t=>zQbr M (lin d t))
  rw [e1 ν₁ h₁,e1 ν₂ h₂,hPeq,add_sub_add_left_eq_sub]
  calc ‖∫ t,OMA.Ty.R M (lin d t) ∂ν₁-∫ t,OMA.Ty.R M (lin d t) ∂ν₂‖
       <= ‖∫ t,OMA.Ty.R M (lin d t) ∂ν₁‖ + ‖∫ t,OMA.Ty.R M (lin d t) ∂ν₂‖ :=norm_sub_le _ _
    _ ≤ (∫ t,lin d t^M ∂ν₁)/M !+(∫ t,lin d t^M ∂ν₂)/M !:=
        add_le_add (zQft ν₁ h₁) (zQft ν₂ h₂)
    _=2*(∫ t,lin d t^M ∂ν₂)/M !:=by rw [hMeq];ring
end OMA.CL
end
section
open MeasureTheory Filter OMA.CL
open scoped Topology Nat
namespace OMA.TR
noncomputable local instance instMSUT (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUT (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {K:ℕ}
noncomputable def trv (K:ℕ) {n:ℕ} (U:Matrix (Fin n) (Fin n) ℂ):Fin K->ℂ:=
 fun j=>(U^((j:ℕ)+1)).trace
lemma zQ3t (K n:ℕ):Continuous (trv K (n:=n)):=by
 refine continuous_pi fun j=>?_
 exact continuous_id.matrix_trace.comp (continuous_pow _)
noncomputable def gv (K:ℕ) (w:Fin K->ℂ):Fin K->ℂ:=
 fun j=>(Real.sqrt ((j:ℕ)+1):ℂ)*w j
lemma zQ2b (K:ℕ):Continuous (gv K):=by
 refine continuous_pi fun j=>?_
 exact continuous_const.mul (continuous_apply j)
noncomputable def zQ10 (K:ℕ):Measure (Fin K->ℂ):=
 (Measure.pi fun _:Fin K=>OMA.P_arxiv_2409_03687.cg).map (gv K)
instance (K:ℕ):IsProbabilityMeasure (zQ10 K):=by
 unfold zQ10
 exact Measure.isProbabilityMeasure_map (zQ2b K).measurable.aemeasurable
lemma zQ1n (K:ℕ) {n:ℕ} (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)):
 AEMeasurable (fun U:Matrix.unitaryGroup (Fin n) ℂ=>trv K U.val) μ:=
 ((zQ3t K n).comp continuous_subtype_val).measurable.aemeasurable
noncomputable def zQ33 (K:ℕ) {n:ℕ} (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)):
 Measure (Fin K->ℂ):=
 μ.map fun U=>trv K U.val
instance (K:ℕ) {n:ℕ} (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]:
 IsProbabilityMeasure (zQ33 K μ):=by
 unfold zQ33
 exact Measure.isProbabilityMeasure_map (zQ1n K μ)
lemma zQ1a (a b:Fin K->ℕ):Continuous (zQ20 a b):=by
 unfold zQ20
 refine continuous_finset_prod _ fun j _=>?_
 exact ((continuous_apply j).pow _).mul ((Complex.continuous_conj.comp (continuous_apply j)).pow _)
theorem zQf3 (a b:Fin K->ℕ):
    ∫ t,zQ20 a b t ∂zQ10 K=
      if a=b then ∏ j:Fin K,(((j:ℕ)+1:ℂ)^a j*((a j).factorial:ℂ)) else 0:=by
  unfold zQ10
  rw [integral_map (zQ2b K).measurable.aemeasurable
    (zQ1a a b).aestronglyMeasurable]
  set F :Fin K->ℂ->ℂ:=fun j x=>((Real.sqrt ((j:ℕ)+1):ℂ))^(a j+b j)*
        (x^a j*(starRingEnd ℂ) x^b j) with hF
  have e:∀ w:Fin K->ℂ,zQ20 a b (gv K w)=∏ j:Fin K,F j (w j):=by
    intro w
    simp only [zQ20,gv,hF]
    refine Finset.prod_congr rfl fun j _=>?_
    simp only [map_mul,Complex.conj_ofReal,mul_pow,pow_add]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e),integral_fintype_prod_eq_prod F]
  simp only [hF]
  simp_rw [integral_const_mul,OMA.P_arxiv_2409_03687.zQc7]
  have h1:∀ j:Fin K,((Real.sqrt ((j:ℕ)+1):ℂ))^(a j+b j)*
      (if a j=b j then ((a j).factorial:ℂ) else 0)=
      if a j=b j then (((j:ℕ)+1:ℂ)^a j*((a j).factorial:ℂ)) else 0:=by
    intro j
    split_ifs with h
    · rw [h,<-two_mul,pow_mul,<-Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
      simp
    · rw [mul_zero]
  simp_rw [h1]
  rw [Fintype.prod_ite_zero]
  by_cases hab:a=b
  · rw [if_pos (fun j=>congrFun hab j),if_pos hab]
  · rw [if_neg,if_neg hab]
    intro h;exact hab (funext h)
theorem zQaw {n:ℕ} (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
 (zQ8:μ.IsMulLeftInvariant) (a b:Fin K->ℕ) (ha:wdeg a<=n) (hb:wdeg b<=n):
 ∫ t,zQ20 a b t ∂zQ33 K μ=
   if a=b then ∏ j:Fin K,(((j:ℕ)+1:ℂ)^a j*((a j).factorial:ℂ)) else 0:=by
 unfold zQ33
 rw [integral_map (zQ1n K μ) (zQ1a a b).aestronglyMeasurable]
 exact OMA.DS.zQhu n K μ zQ8 a b ha hb
theorem zQmz {n:ℕ} (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
 (zQ8:μ.IsMulLeftInvariant):zQgg n (zQ33 K μ) (zQ10 K):=by
 intro a b ha hb
 rw [zQaw μ zQ8 a b ha hb,zQf3]
theorem zQgi {n:ℕ} (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]:
 zQ1u (zQ33 K μ):=by
 intro a b
 unfold zQ33
 rw [integrable_map_measure (zQ1a a b).aestronglyMeasurable (zQ1n K μ)]
 haveI:=OMA.WeylU.zQf n
 exact ((zQ1a a b).comp ((zQ3t K n).comp continuous_subtype_val)).integrable_of_hasCompactSupport
  (HasCompactSupport.of_compactSpace _)
theorem zQcu:zQ1u (zQ10 K):=by
 intro a b
 unfold zQ10
 rw [integrable_map_measure (zQ1a a b).aestronglyMeasurable
  (zQ2b K).measurable.aemeasurable]
 have e:(zQ20 a b∘gv K)=fun w:Fin K->ℂ=>∏ j:Fin K,
  ((Real.sqrt ((j:ℕ)+1):ℂ))^(a j+b j)*(w j^a j*(starRingEnd ℂ) (w j)^b j):=by
  funext w
  simp only [Function.comp,zQ20,gv]
  refine Finset.prod_congr rfl fun j _=>?_
  simp only [map_mul,Complex.conj_ofReal,mul_pow,pow_add]
  ring
 rw [e]
 exact Integrable.fintype_prod
  (fun j=>(OMA.P_arxiv_2409_03687.zQ31 (a j) (b j)).const_mul _)
end OMA.TR
end
section
open MeasureTheory Filter OMA.CL
open scoped Topology Nat
namespace OMA.TR
noncomputable local instance instMSUB (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUB (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {K:ℕ}
lemma zQgj (r:ℕ):∫ w, ‖w‖ ^(2*r) ∂OMA.P_arxiv_2409_03687.cg=(r !:ℝ):=by
 have h:=OMA.P_arxiv_2409_03687.zQc7 r r
 rw [if_pos rfl] at h
 have e:∀ w:ℂ,w^r*(starRingEnd ℂ) w^r=((‖w‖ ^(2*r):ℝ):ℂ):=by
  intro w
  rw [←mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,pow_mul]
  push_cast;ring
 simp_rw [e] at h
 rw [integral_complex_ofReal] at h
 exact_mod_cast h
lemma zQ1c (r:ℕ):
 Integrable (fun w:ℂ=> ‖w‖ ^(2*r)) OMA.P_arxiv_2409_03687.cg:=by
 have h:=(OMA.P_arxiv_2409_03687.zQ31 r r).norm
 refine h.congr (Filter.Eventually.of_forall fun w=>?_)
 simp only [norm_mul,norm_pow,Complex.norm_conj]
 ring
noncomputable def Dc (d:Fin K->ℂ):ℝ:=∑ j:Fin K, ‖d j‖ *Real.sqrt ((j:ℕ)+1)
lemma zQhw (d:Fin K->ℂ):0<=Dc d:=
 Finset.sum_nonneg fun j _=>mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
lemma zQcv (d:Fin K->ℂ) (w:Fin K->ℂ):
    |lin d (gv K w)| <=Dc d*∑ j, ‖w j‖ :=by
  unfold lin gv
  calc |(∑ j,d j*((Real.sqrt ((j:ℕ)+1):ℂ)*w j)).re|
       <= ‖∑ j,d j*((Real.sqrt ((j:ℕ)+1):ℂ)*w j)‖ :=Complex.abs_re_le_norm _
    _<=∑ j, ‖d j*((Real.sqrt ((j:ℕ)+1):ℂ)*w j)‖ :=norm_sum_le _ _
    _ = ∑ j,(‖d j‖ *Real.sqrt ((j:ℕ)+1))* ‖w j‖ :=by
        refine Finset.sum_congr rfl fun j _=>?_
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
    _ ≤ ∑ j,Dc d* ‖w j‖ :=by
        refine Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact Finset.single_le_sum (f:=fun i:Fin K=> ‖d i‖ *Real.sqrt ((i:ℕ)+1))
          (fun i _=>mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Finset.mem_univ j)
    _=Dc d*∑ j, ‖w j‖ :=by rw [Finset.mul_sum]
theorem zQax (d:Fin K->ℂ) (r:ℕ):
    ∫ t,lin d t^(2*r) ∂zQ10 K<=((Dc d)^2*(K:ℝ)^2)^r*(r !:ℝ):=by
  rcases r with _ | r
  · simp
  have zQ5q:Continuous fun t:Fin K->ℂ=>lin d t^(2*(r+1)):=by
    unfold lin;fun_prop
  unfold zQ10
  rw [integral_map (zQ2b K).measurable.aemeasurable zQ5q.aestronglyMeasurable]
  have zQmj :∀ w:Fin K->ℂ,lin d (gv K w)^(2*(r+1))<=
      (Dc d)^(2*(r+1))*((K:ℝ)^(2*r+1)*∑ j, ‖w j‖ ^(2*(r+1))):=by
    intro w
    have h1:lin d (gv K w)^(2*(r+1))= |lin d (gv K w)| ^(2*(r+1)):=by
      rw [pow_mul,<-sq_abs,<-pow_mul]
    rw [h1]
    calc |lin d (gv K w)| ^(2*(r+1))<=(Dc d*∑ j, ‖w j‖)^(2*(r+1)):=
          pow_le_pow_left₀ (abs_nonneg _) (zQcv d w) _
      _ = (Dc d)^(2*(r+1))*(∑ j, ‖w j‖)^(2*r+1+1):=by
          rw [mul_pow];ring_nf
      _ ≤ (Dc d)^(2*(r+1))*((K:ℝ)^(2*r+1)*∑ j, ‖w j‖ ^(2*r+1+1)):=by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zQhw d) _)
          have:=pow_sum_le_card_mul_sum_pow (s:=(Finset.univ:Finset (Fin K)))
            (f:=fun j=> ‖w j‖) (fun j _=>norm_nonneg _) (2*r+1)
          simpa using this
      _ = (Dc d)^(2*(r+1))*((K:ℝ)^(2*r+1)*∑ j, ‖w j‖ ^(2*(r+1))):=by
          ring_nf
  have zQjj:Integrable (fun w:Fin K->ℂ=>∑ j, ‖w j‖ ^(2*(r+1)))
      (Measure.pi fun _:Fin K=>OMA.P_arxiv_2409_03687.cg):=by
    refine integrable_finset_sum _ fun j _=>?_
    have hmp:=measurePreserving_eval (fun _:Fin K=>OMA.P_arxiv_2409_03687.cg) j
    exact (integrable_map_measure (by rw [hmp.map_eq];exact (zQ1c (r+1)).aestronglyMeasurable)
      hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq];exact zQ1c (r+1))
  have hE :∫ w,∑ j, ‖w j‖ ^(2*(r+1)) ∂(Measure.pi fun _:Fin K=>OMA.P_arxiv_2409_03687.cg)=
      K*((r+1) !:ℝ):=by
    rw [integral_finset_sum _ fun j _=>?_]
    · have:∀ j:Fin K,∫ w, ‖w j‖ ^(2*(r+1)) ∂(Measure.pi fun _:Fin K=>OMA.P_arxiv_2409_03687.cg)
          =((r+1) !:ℝ):=by
        intro j
        have hmp:=measurePreserving_eval (fun _:Fin K=>OMA.P_arxiv_2409_03687.cg) j
        have h2:=integral_map (f:=fun w:ℂ=> ‖w‖ ^(2*(r+1))) hmp.measurable.aemeasurable
          (by rw [hmp.map_eq];exact (zQ1c (r+1)).aestronglyMeasurable)
        rw [hmp.map_eq] at h2
        rw [←zQgj (r+1),h2]
      simp_rw [this]
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    · have hmp:=measurePreserving_eval (fun _:Fin K=>OMA.P_arxiv_2409_03687.cg) j
      exact (integrable_map_measure
        (by rw [hmp.map_eq];exact (zQ1c (r+1)).aestronglyMeasurable)
        hmp.measurable.aemeasurable).mp (by rw [hmp.map_eq];exact zQ1c (r+1))
  calc ∫ w,lin d (gv K w)^(2*(r+1)) ∂(Measure.pi fun _:Fin K=>OMA.P_arxiv_2409_03687.cg)
      ≤ ∫ w,(Dc d)^(2*(r+1))*((K:ℝ)^(2*r+1)*∑ j, ‖w j‖ ^(2*(r+1)))
          ∂(Measure.pi fun _:Fin K=>OMA.P_arxiv_2409_03687.cg):=by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w=>?_)
          ((zQjj.const_mul _).const_mul _) (Filter.Eventually.of_forall zQmj)
        show 0<=lin d (gv K w)^(2*(r+1))
        rw [pow_mul];positivity
    _ = (Dc d)^(2*(r+1))*((K:ℝ)^(2*r+1)*(K*((r+1) !:ℝ))):=by
        rw [integral_const_mul,integral_const_mul,hE]
    _=((Dc d)^2*(K:ℝ)^2)^(r+1)*((r+1) !:ℝ):=by ring
lemma zQ80 (r:ℕ):((r !:ℝ)/((2*r) !:ℝ))<=1/(r !:ℝ):=by
 have h1:(r !*r !:ℕ)<=(2*r) !:=by
  rw [two_mul]
  exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add r r)
 have hr:(0:ℝ)<r !:=by exact_mod_cast Nat.factorial_pos r
 have h2:(0:ℝ)<(2*r) !:=by exact_mod_cast Nat.factorial_pos _
 rw [div_le_div_iff₀ h2 hr]
 have:((r !*r !:ℕ):ℝ)<=((2*r) !:ℝ):=by exact_mod_cast h1
 push_cast at this
 nlinarith
theorem zQ6z (μ:(n:ℕ)->Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [∀ n,IsProbabilityMeasure (μ n)] (zQ8:∀ n,(μ n).IsMulLeftInvariant) (d:Fin K->ℂ):
    Tendsto (fun n=>∫ t,Complex.exp ((lin d t:ℂ)*Complex.I) ∂zQ33 K (μ n)) atTop
      (𝓝 (∫ t,Complex.exp ((lin d t:ℂ)*Complex.I) ∂zQ10 K)):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B:ℝ:=(Dc d)^2*(K:ℝ)^2 with hB
  have hlim:=FloorSemiring.tendsto_pow_div_factorial_atTop B
  obtain ⟨r,hr⟩:=(Metric.tendsto_atTop.mp hlim) (ε/4) (by positivity)
  have hr':=hr r le_rfl
  rw [Real.dist_eq,sub_zero] at hr'
  refine ⟨K*(2*r),fun n hn=>?_⟩
  rw [dist_eq_norm]
  have zQmk:=zQct (r:=r) (zQmz (K:=K) (μ n) (zQ8 n)) (zQgi (μ n)) zQcu d hn
  have hB0:0<=B:=by positivity
  calc ‖∫ t,Complex.exp ((lin d t:ℂ)*Complex.I) ∂zQ33 K (μ n)-
        ∫ t,Complex.exp ((lin d t:ℂ)*Complex.I) ∂zQ10 K‖
       <=2*(∫ t,lin d t^(2*r) ∂zQ10 K)/(2*r)!:=zQmk
    _ ≤ 2*(B^r*(r !:ℝ))/(2*r)!:=by
        gcongr
        exact zQax d r
    _=2*B^r*((r !:ℝ)/(2*r)!):=by ring
    _ ≤ 2*B^r*(1/(r !:ℝ)):=
        mul_le_mul_of_nonneg_left (zQ80 r) (by positivity)
    _=2*(B^r/r !):=by ring
    _ ≤ 2*(ε/4):=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hr'.le) (by norm_num)
    _<ε:=by linarith
end OMA.TR
end
section
open MeasureTheory Filter Complex
open OMA.S_arxiv_2409_03687
open scoped Topology
namespace OMA.SR
variable {n:ℕ}
noncomputable def αc (z:ℂ) (k:ℕ):ℂ:=-(z^(k+1)/((k:ℂ)+1))
noncomputable def βc (z:ℂ) (k:ℕ):ℂ:=-(z^k)
noncomputable def Aser (z:ℂ) (U:Matrix (Fin n) (Fin n) ℂ):ℂ:=
 ∑' k:ℕ,αc z k*(starRingEnd ℂ) ((U^(k+1)).trace)
noncomputable def zQq (z:ℂ) (U:Matrix (Fin n) (Fin n) ℂ):ℂ:=
 ∑' k:ℕ,βc z k*(starRingEnd ℂ) ((U^(k+1)).trace)
lemma zQ4p (z:ℂ) (k:ℕ): ‖αc z k‖ <= ‖z‖ ^(k+1):=by
  unfold αc
  rw [norm_neg,norm_div,norm_pow]
  have h1:(1:ℝ)<= ‖((k:ℂ)+1)‖ :=by
    rw [show ((k:ℂ)+1)=(((k+1:ℕ):ℝ):ℂ) by push_cast;ring,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.succ_pos k
  exact div_le_self (by positivity) h1
lemma zQ6i (z:ℂ) (k:ℕ): ‖βc z k‖ <= ‖z‖ ^k:=by
 unfold βc;rw [norm_neg,norm_pow]
lemma zQ12 {U:Matrix (Fin n) (Fin n) ℂ} (hU:U∈Matrix.unitaryGroup (Fin n) ℂ) (m:ℕ):
 ‖(U^m).trace‖ <=n:=by
 have hm:U^m∈Matrix.unitaryGroup (Fin n) ℂ:=pow_mem hU m
 have hu:Matrix.conjTranspose (U^m)*U^m=1:=by
  have:=Matrix.mem_unitaryGroup_iff'.mp hm
  rwa [Matrix.star_eq_conjTranspose] at this
 calc ‖(U^m).trace‖ <=∑ i, ‖(U^m) i i‖ :=norm_sum_le _ _
  _<=∑ _i:Fin n,(1:ℝ):=Finset.sum_le_sum fun i _=>OMA.HaarProj.zQ4f hu i i
  _=n:=by simp
lemma zQgk {z:ℂ} (hz: ‖z‖ <1) {U:Matrix (Fin n) (Fin n) ℂ}
    (hU:U∈Matrix.unitaryGroup (Fin n) ℂ):
    Summable fun k:ℕ=>αc z k*(starRingEnd ℂ) ((U^(k+1)).trace):=by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (n:ℝ))
    fun k=>?_
  rw [norm_mul,Complex.norm_conj]
  calc ‖αc z k‖ * ‖(U^(k+1)).trace‖ <= ‖z‖ ^(k+1)*n:=
        mul_le_mul (zQ4p z k) (zQ12 hU _) (norm_nonneg _) (by positivity)
    _ ≤ n * ‖z‖ ^k:=by
        rw [pow_succ]
        have h1: ‖z‖ <=1:=hz.le
        have:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg z) k)) (Nat.cast_nonneg n:(0:ℝ)<=n)
        linarith [this]
lemma zQgl {z:ℂ} (hz: ‖z‖ <1) {U:Matrix (Fin n) (Fin n) ℂ}
 (hU:U∈Matrix.unitaryGroup (Fin n) ℂ):
 Summable fun k:ℕ=>βc z k*(starRingEnd ℂ) ((U^(k+1)).trace):=by
 refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (n:ℝ))
  fun k=>?_
 rw [norm_mul,Complex.norm_conj]
 calc ‖βc z k‖ * ‖(U^(k+1)).trace‖ <= ‖z‖ ^k*n:=
       mul_le_mul (zQ6i z k) (zQ12 hU _) (norm_nonneg _) (by positivity)
  _=n* ‖z‖ ^k:=by ring
lemma zQ3m {z:ℂ} (hz: ‖z‖ <1):
    Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>Aser z U.val:=by
  unfold Aser
  refine continuous_tsum (fun k=>?_) ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (n:ℝ))
    fun k U=>?_
  · exact continuous_const.mul (Complex.continuous_conj.comp
      ((continuous_id.matrix_trace.comp (continuous_pow _)).comp continuous_subtype_val))
  · rw [norm_mul,Complex.norm_conj]
    calc ‖αc z k‖ * ‖(U.val^(k+1)).trace‖ <= ‖z‖ ^(k+1)*n:=
          mul_le_mul (zQ4p z k) (zQ12 U.2 _) (norm_nonneg _) (by positivity)
      _ ≤ n * ‖z‖ ^k:=by
          rw [pow_succ]
          have h1: ‖z‖ <=1:=hz.le
          have:=mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg z) k)) (Nat.cast_nonneg n:(0:ℝ)<=n)
          linarith [this]
lemma zQ1d {z:ℂ} (hz: ‖z‖ <1):
    Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>zQq z U.val:=by
  unfold zQq
  refine continuous_tsum (fun k=>?_) ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (n:ℝ))
    fun k U=>?_
  · exact continuous_const.mul (Complex.continuous_conj.comp
      ((continuous_id.matrix_trace.comp (continuous_pow _)).comp continuous_subtype_val))
  · rw [norm_mul,Complex.norm_conj]
    calc ‖βc z k‖ * ‖(U.val^(k+1)).trace‖ <= ‖z‖ ^k*n:=
          mul_le_mul (zQ6i z k) (zQ12 U.2 _) (norm_nonneg _) (by positivity)
      _=n* ‖z‖ ^k:=by ring
lemma zQ64 (g U:Matrix.unitaryGroup (Fin n) ℂ) (m:ℕ):
    ((g*U*g⁻¹).val^m).trace=(U.val^m).trace:=by
  have hg:g.val*(g⁻¹).val=1:=by
    rw [←Matrix.UnitaryGroup.mul_val,mul_inv_cancel];rfl
  have hg':(g⁻¹).val*g.val=1:=by
    rw [←Matrix.UnitaryGroup.mul_val,inv_mul_cancel];rfl
  have e:∀ m:ℕ,(g*U*g⁻¹).val^m=g.val*U.val^m*(g⁻¹).val:=by
    intro m
    induction m with
    | zero=>simp [hg]
    | succ m ih=>
      rw [pow_succ,ih,pow_succ]
      simp only [Matrix.UnitaryGroup.mul_val]
      calc g.val*U.val^m*(g⁻¹).val*(g.val*U.val*(g⁻¹).val)
          = g.val*U.val^m*((g⁻¹).val*g.val)*U.val*(g⁻¹).val:=by
            simp only [Matrix.mul_assoc]
        _ = g.val*(U.val^m*U.val)*(g⁻¹).val:=by
            rw [hg',Matrix.mul_one];simp only [Matrix.mul_assoc]
  rw [e,Matrix.trace_mul_cycle,hg',Matrix.one_mul]
lemma zQhx (z:ℂ) (g U:Matrix.unitaryGroup (Fin n) ℂ):
 Aser z (g*U*g⁻¹).val=Aser z U.val:=by
 unfold Aser;simp_rw [zQ64]
lemma zQ81 (z:ℂ) (g U:Matrix.unitaryGroup (Fin n) ℂ):
 zQq z (g*U*g⁻¹).val=zQq z U.val:=by
 unfold zQq;simp_rw [zQ64]
lemma zQ5h (θ:Fin n->ℝ) (m:ℕ):
 ((OMA.WeylU.zQd θ).val^m).trace=∑ j,Complex.exp (θ j*Complex.I)^m:=by
 simp only [OMA.WeylU.zQd,Matrix.diagonal_pow,Matrix.trace_diagonal,Pi.pow_apply]
lemma zQ82 (x:ℝ) (m:ℕ):
 (starRingEnd ℂ) (Complex.exp (x*Complex.I)^m)=Complex.exp (-(x*Complex.I))^m:=by
 rw [map_pow,<-Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
lemma zQca {z:ℂ} (hz: ‖z‖ <1) (θ:Fin n->ℝ):
    Aser z (OMA.WeylU.zQd θ).val=
      ∑ j,Complex.log (1-z*Complex.exp (-(θ j*Complex.I))):=by
  unfold Aser
  simp_rw [zQ5h,map_sum,zQ82,Finset.mul_sum]
  have hx:∀ j:Fin n, ‖z*Complex.exp (-(θ j*Complex.I))‖ <1:=by
    intro j
    rw [norm_mul,show-((θ j:ℂ)*Complex.I)=((-θ j:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hz
  have hs:∀ j:Fin n,HasSum (fun k:ℕ=>αc z k*Complex.exp (-(θ j*Complex.I))^(k+1))
      (Complex.log (1-z*Complex.exp (-(θ j*Complex.I)))):=by
    intro j
    have h:=(Complex.hasSum_taylorSeries_neg_log' (hx j)).neg
    rw [neg_neg] at h
    have e:(fun k:ℕ=>αc z k*Complex.exp (-(θ j*Complex.I))^(k+1))=
        fun k:ℕ=>-((z*Complex.exp (-(θ j*Complex.I)))^(k+1)/((k:ℂ)+1)):=by
      funext k;unfold αc;rw [mul_pow];ring
    rw [e];exact h
  rw [Summable.tsum_finsetSum (fun j _=>(hs j).summable)]
  exact Finset.sum_congr rfl fun j _=>(hs j).tsum_eq
lemma zQcb {z:ℂ} (hz: ‖z‖ <1) (θ:Fin n->ℝ):
    zQq z (OMA.WeylU.zQd θ).val=
      ∑ j,-(Complex.exp (-(θ j*Complex.I))/(1-z*Complex.exp (-(θ j*Complex.I)))):=by
  unfold zQq
  simp_rw [zQ5h,map_sum,zQ82,Finset.mul_sum]
  have hx:∀ j:Fin n, ‖z*Complex.exp (-(θ j*Complex.I))‖ <1:=by
    intro j
    rw [norm_mul,show-((θ j:ℂ)*Complex.I)=((-θ j:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.norm_exp_ofReal_mul_I,mul_one]
    exact hz
  have hs:∀ j:Fin n,HasSum (fun k:ℕ=>βc z k*Complex.exp (-(θ j*Complex.I))^(k+1))
      (-(Complex.exp (-(θ j*Complex.I))/(1-z*Complex.exp (-(θ j*Complex.I))))):=by
    intro j
    have h:=((hasSum_geometric_of_norm_lt_one (hx j)).mul_left
      (Complex.exp (-(θ j*Complex.I)))).neg
    have e:(fun k:ℕ=>βc z k*Complex.exp (-(θ j*Complex.I))^(k+1))=
        fun k:ℕ=>-(Complex.exp (-(θ j*Complex.I))*(z*Complex.exp (-(θ j*Complex.I)))^k):=by
      funext k;unfold βc;rw [pow_succ,mul_pow];ring
    rw [e,div_eq_mul_inv];exact h
  rw [Summable.tsum_finsetSum (fun j _=>(hs j).summable)]
  exact Finset.sum_congr rfl fun j _=>(hs j).tsum_eq
lemma zQ2g (θ:Fin n->ℝ) (w:ℂ):
    characteristic (OMA.WeylU.zQd θ) w=∏ j,(1-w*Complex.exp (-(θ j*Complex.I))):=by
  have e:(1:Matrix (Fin n) (Fin n) ℂ)-w•star (OMA.WeylU.zQd θ).val=
      Matrix.diagonal fun j=>1-w*Complex.exp (-(θ j*Complex.I)):=by
    ext i j
    simp only [OMA.WeylU.zQd,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
      Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply,smul_eq_mul]
    split_ifs with h
    · subst h
      simp only [Pi.star_apply,RCLike.star_def,<-Complex.exp_conj,map_mul,Complex.conj_ofReal,
        Complex.conj_I,mul_neg]
    · simp
  rw [OMA.S_arxiv_2409_03687.characteristic,e,Matrix.det_diagonal]
theorem zQ5i {z:ℂ} (hz: ‖z‖ <1) (θ:Fin n->ℝ):
 deriv (characteristic (OMA.WeylU.zQd θ)) z=
  Complex.exp (Aser z (OMA.WeylU.zQd θ).val)*zQq z (OMA.WeylU.zQd θ).val:=by
 set c:Fin n->ℂ:=fun j=>Complex.exp (-(θ j*Complex.I)) with hc
 have hc1:∀ j, ‖c j‖ =1:=fun j=>by
  simp only [hc]
  rw [show-((θ j:ℂ)*Complex.I)=((-θ j:ℝ):ℂ)*Complex.I by push_cast;ring,
   Complex.norm_exp_ofReal_mul_I]
 have hcz:∀ j,1-z*c j≠0:=by
  intro j h
  have h1:z*c j=1:=by linear_combination-h
  have: ‖z*c j‖ =1:=by rw [h1,norm_one]
  rw [norm_mul,hc1,mul_one] at this
  linarith
 have hfun:characteristic (OMA.WeylU.zQd θ)=fun w=>∏ j,(1-w*c j):=by
  funext w;rw [zQ2g]
 have hd:HasDerivAt (fun w=>∏ j,(1-w*c j))
  (∑ j,(∏ i∈Finset.univ.erase j,(1-z*c i))•(-(c j))) z:=by
  have:=HasDerivAt.fun_finsetProd (u:=Finset.univ) (f:=fun j w=>1-w*c j)
   (f':=fun j=>-(c j)) (x:=z) (fun j _=>by
        simpa using ((hasDerivAt_id z).mul_const (c j)).const_sub 1)
  exact this
 rw [hfun,hd.deriv,zQca hz,zQcb hz,Complex.exp_sum]
 have hexp:∀ j,Complex.exp (Complex.log (1-z*c j))=1-z*c j:=
  fun j=>Complex.exp_log (hcz j)
 simp_rw [hc] at hexp hcz ⊢
 simp_rw [hexp]
 rw [Finset.mul_sum]
 have key:∀ P w:ℂ,1-z*w≠0->P*-w=P*(1-z*w)*-(w/(1-z*w)):=by
  intro P w hw
  have:(1-z*w)*(1-z*w)⁻¹=1:=mul_inv_cancel₀ hw
  linear_combination (P*w)*this
 refine Finset.sum_congr rfl fun j _=>?_
 rw [smul_eq_mul,<-Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
 exact key _ _ (hcz j)
end OMA.SR
end
section
open MeasureTheory Filter Complex OMA.CL OMA.TR OMA.SR
open scoped Topology Nat
namespace OMA.PR
noncomputable local instance instMSUP (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUP (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {n:ℕ}
lemma zQ5j {ι:Type*} [Fintype ι] [DecidableEq ι] (f:ι->ℂ) (i0:ι):
 ∏ i,f i^(Pi.single i0 1:ι->ℕ) i=f i0:=by
 rw [Finset.prod_eq_single i0]
 · simp
 · intro i _ hi;simp [Pi.single_apply,hi]
 · intro h;exact absurd (Finset.mem_univ _) h
lemma zQ9a {i0:Fin n}:wdeg (Pi.single i0 1:Fin n->ℕ)=(i0:ℕ)+1:=by
 unfold wdeg
 rw [Finset.sum_eq_single i0]
 · simp
 · intro i _ hi;simp [Pi.single_apply,hi]
 · intro h;exact absurd (Finset.mem_univ _) h
lemma zQo (m:ℕ):
 Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>(U.val^m).trace:=
 (continuous_id.matrix_trace.comp (continuous_pow _)).comp continuous_subtype_val
lemma zQ1o (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
 {f:Matrix.unitaryGroup (Fin n) ℂ->ℂ} (hf:Continuous f):Integrable f μ:=by
 haveI:=OMA.WeylU.zQf n
 exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma zQ5 (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ))
 [IsProbabilityMeasure μ] {f:Matrix.unitaryGroup (Fin n) ℂ->ℝ} (hf:Continuous f):
 Integrable f μ:=by
 haveI:=OMA.WeylU.zQf n
 exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem tr2 (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) {j k:ℕ} (hj:j+1<=n) (hk:k+1<=n):
    ∫ U,(U.val^(k+1)).trace*(starRingEnd ℂ) ((U.val^(j+1)).trace) ∂μ=
      if j=k then ((k:ℂ)+1) else 0:=by
  have hjn:j<n:=by omega
  have hkn:k<n:=by omega
  have h:=zQaw (K:=n) μ zQ8 (Pi.single ⟨k,hkn⟩ 1) (Pi.single ⟨j,hjn⟩ 1)
    (by rw [zQ9a];exact hk) (by rw [zQ9a];exact hj)
  unfold zQ33 at h
  rw [integral_map (zQ1n n μ) (zQ1a _ _).aestronglyMeasurable] at h
  have e:∀ U:Matrix.unitaryGroup (Fin n) ℂ,
      zQ20 (Pi.single ⟨k,hkn⟩ 1) (Pi.single ⟨j,hjn⟩ 1) (trv n U.val)=
        (U.val^(k+1)).trace*(starRingEnd ℂ) ((U.val^(j+1)).trace):=by
    intro U
    unfold zQ20
    rw [Finset.prod_mul_distrib,zQ5j,zQ5j (fun i=>(starRingEnd ℂ) (trv n U.val i))]
    rfl
  simp_rw [e] at h
  rw [h]
  by_cases hjk:j=k
  · subst hjk
    rw [if_pos rfl,if_pos rfl,Finset.prod_eq_single (⟨j,hjn⟩:Fin n)]
    · simp
    · intro i _ hi;simp [Pi.single_apply,hi]
    · intro h;exact absurd (Finset.mem_univ _) h
  · rw [if_neg,if_neg hjk]
    intro hab
    have:=congrFun hab ⟨k,hkn⟩
    have h2:(⟨k,hkn⟩:Fin n)≠⟨j,hjn⟩:=fun h=>hjk (by simp [Fin.ext_iff] at h;omega)
    rw [Pi.single_eq_same,Pi.single_eq_of_ne h2] at this
    exact one_ne_zero this
theorem zQlb (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) (S:Finset ℕ) (hS:∀ k∈S,k+1<=n) (c:ℕ->ℂ):
    ∫ U, ‖∑ k∈S,c k*(starRingEnd ℂ) ((U.val^(k+1)).trace)‖ ^2 ∂μ=
      ∑ k∈S, ‖c k‖ ^2*((k:ℝ)+1):=by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  have e:∀ U:Matrix.unitaryGroup (Fin n) ℂ,
      ((‖∑ k∈S,c k*(starRingEnd ℂ) ((U.val^(k+1)).trace)‖ ^2:ℝ):ℂ)=
        ∑ j∈S,∑ k∈S,(c j*(starRingEnd ℂ) (c k))*
          ((U.val^(k+1)).trace*(starRingEnd ℂ) ((U.val^(j+1)).trace)):=by
    intro U
    rw [Complex.ofReal_pow,<-Complex.mul_conj',map_sum,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>?_
    simp only [map_mul,Complex.conj_conj]
    ring
  simp_rw [e]
  have hint:∀ j k:ℕ,Integrable (fun U:Matrix.unitaryGroup (Fin n) ℂ=>(c j*(starRingEnd ℂ) (c k))*
      ((U.val^(k+1)).trace*(starRingEnd ℂ) ((U.val^(j+1)).trace))) μ:=fun j k=>
    zQ1o μ (continuous_const.mul ((zQo _).mul
      (Complex.continuous_conj.comp (zQo _))))
  rw [integral_finset_sum _ fun j _=>integrable_finset_sum _ fun k _=>hint j k]
  have hin:∀ j∈S,∫ U,∑ k∈S,(c j*(starRingEnd ℂ) (c k))*
      ((U.val^(k+1)).trace*(starRingEnd ℂ) ((U.val^(j+1)).trace)) ∂μ=
        ((‖c j‖ ^2*((j:ℝ)+1):ℝ):ℂ):=by
    intro j hj
    rw [integral_finset_sum _ fun k _=>hint j k]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_single j]
    · rw [tr2 μ zQ8 (hS j hj) (hS j hj),if_pos rfl,Complex.mul_conj']
      push_cast;ring
    · intro k hk hkj
      rw [tr2 μ zQ8 (hS j hj) (hS k hk),if_neg (Ne.symm hkj),mul_zero]
    · intro h;exact absurd hj h
  rw [Finset.sum_congr rfl hin,Complex.ofReal_sum]
lemma zQgm (x:ℝ) {ε:ℝ} (hε:0<ε): |x| <=ε/2+x^2/(2*ε):=by
 have h:=sq_nonneg (|x| -ε)
 rw [sub_sq,sq_abs] at h
 rw [div_add_div _ _ (by norm_num:(2:ℝ)≠0) (by positivity),le_div_iff₀ (by positivity)]
 nlinarith
theorem zQhy (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) (S:Finset ℕ) (hS:∀ k∈S,k+1<=n) (c:ℕ->ℂ) {ε:ℝ}
    (hε:0<ε):
    ∫ U, ‖∑ k∈S,c k*(starRingEnd ℂ) ((U.val^(k+1)).trace)‖ ∂μ<=
      ε/2+(∑ k∈S, ‖c k‖ ^2*((k:ℝ)+1))/(2*ε):=by
  have zQ5q:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      ∑ k∈S,c k*(starRingEnd ℂ) ((U.val^(k+1)).trace):=
    continuous_finset_sum _ fun k _=>continuous_const.mul
      (Complex.continuous_conj.comp (zQo _))
  rw [←zQlb μ zQ8 S hS c]
  have h1:=zQ5 μ zQ5q.norm
  have h2:Integrable (fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      ‖∑ k∈S,c k*(starRingEnd ℂ) ((U.val^(k+1)).trace)‖ ^2) μ:=
    zQ5 μ (zQ5q.norm.pow 2)
  calc ∫ U, ‖∑ k∈S,c k*(starRingEnd ℂ) ((U.val^(k+1)).trace)‖ ∂μ
      ≤ ∫ U,(ε/2+ ‖∑ k∈S,c k*(starRingEnd ℂ) ((U.val^(k+1)).trace)‖ ^2/(2*ε)) ∂μ:=by
        refine integral_mono h1 ((integrable_const _).add (h2.div_const _)) fun U=>?_
        have:=zQgm (‖∑ k∈S,c k*(starRingEnd ℂ) ((U.val^(k+1)).trace)‖) hε
        rwa [abs_of_nonneg (norm_nonneg _)] at this
    _ = ε/2+(∫ U, ‖∑ k∈S,c k*(starRingEnd ℂ) ((U.val^(k+1)).trace)‖ ^2 ∂μ)/(2*ε):=by
        rw [integral_add (integrable_const _) (h2.div_const _),integral_const,integral_div]
        simp
end OMA.PR
end
section
open MeasureTheory Filter Complex OMA.CL OMA.TR OMA.SR
open scoped Topology Nat
namespace OMA.PR
theorem zQ8z {K:ℕ} (d:Fin K->ℂ):
 ∫ t,Complex.exp ((lin d t:ℂ)*Complex.I) ∂zQ10 K=
   Complex.exp (-((∑ j:Fin K, ‖d j‖ ^2*((j:ℝ)+1))/4:ℝ)):=by
 unfold zQ10
 have hc:Continuous fun t:Fin K->ℂ=>Complex.exp ((lin d t:ℂ)*Complex.I):=by
  unfold lin;fun_prop
 rw [integral_map (zQ2b K).measurable.aemeasurable hc.aestronglyMeasurable]
 set F:Fin K->ℂ->ℂ:=fun j w=>Complex.exp ((((d j*(Real.sqrt ((j:ℕ)+1):ℂ))*w).re:ℂ)*
  Complex.I) with hF
 have e:∀ w:Fin K->ℂ,Complex.exp ((lin d (gv K w):ℂ)*Complex.I)=∏ j,F j (w j):=by
  intro w
  simp only [lin,gv,hF,Complex.re_sum,Complex.ofReal_sum,Finset.sum_mul,<-Complex.exp_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _=>?_
  ring_nf
 rw [integral_congr_ae (Filter.Eventually.of_forall e),integral_fintype_prod_eq_prod F]
 have hn:∀ j:Fin K, ‖d j*(Real.sqrt ((j:ℕ)+1):ℂ)‖ ^2= ‖d j‖ ^2*((j:ℝ)+1):=by
  intro j
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
   Real.sq_sqrt (by positivity)]
 simp only [hF,OMA.P_arxiv_2409_03687.zQ6h,hn]
 rw [←Complex.exp_sum]
 congr 1
 rw [Finset.sum_div,Complex.ofReal_sum,Finset.sum_neg_distrib]
end OMA.PR
end
section
open MeasureTheory Filter Complex OMA.CL OMA.TR OMA.SR OMA.P_arxiv_2409_03687
open scoped Topology Nat ComplexConjugate InnerProductSpace RealInnerProductSpace
namespace OMA.PR
abbrev E2:=WithLp 2 (ℂ× ℂ)
noncomputable def zQl (a b:ℂ):E2:=WithLp.toLp 2 (a,b)
lemma zQ3n (a b:ℂ) (t:E2):
 ⟪zQl a b,t⟫_ℝ=((WithLp.ofLp t).1*conj a).re+((WithLp.ofLp t).2*conj b).re:=by
 rw [WithLp.prod_inner_apply,Complex.inner,Complex.inner]
 rfl
lemma zQ4k:Continuous fun p:ℂ× ℂ=>zQl p.1 p.2:=
 (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.continuous.comp continuous_id |>.congr fun p=>rfl
noncomputable def zQ2u (z:ℂ) (w:ℂ× ℂ):E2:=
 zQl (z*w.1+(dlt z:ℂ)*w.2) (w.1/(1-(‖z‖ :ℂ)^2))
noncomputable def dco (z u v:ℂ) (k:ℕ):ℂ:=u*conj (αc z k)+v*conj (βc z k)
lemma zQf4 (z u v:ℂ) (k:ℕ):
    ‖dco z u v k‖ ^2*((k:ℝ)+1)=
      ‖u‖ ^2*(‖z‖ ^2)^(k+1)/((k:ℝ)+1)+
        2*(conj z*u*conj v).re*(‖z‖ ^2)^k+ ‖v‖ ^2*((k:ℝ)+1)*(‖z‖ ^2)^k:=by
  have hk:((k:ℝ)+1)≠0:=by positivity
  have hkc:((k:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero k
  have hcast:((k:ℂ)+1)=(((k:ℝ)+1:ℝ):ℂ):=by push_cast;ring
  unfold dco αc βc
  have e:u*conj (-(z^(k+1)/((k:ℂ)+1)))+v*conj (-(z^k))=
      -(conj z^k*(conj z*u/((k:ℂ)+1)+v)):=by
    simp only [map_neg,map_div₀,map_pow,map_add,map_natCast,map_one]
    field_simp
    ring
  have hk1:Complex.normSq ((k:ℂ)+1)=((k:ℝ)+1)^2:=by
    rw [hcast,Complex.normSq_ofReal];ring
  have h2:(conj z*u/((k:ℂ)+1)*conj v).re=(conj z*u*conj v).re/((k:ℝ)+1):=by
    rw [div_mul_eq_mul_div,hcast,Complex.div_ofReal_re]
  rw [e,norm_neg,norm_mul,mul_pow,norm_pow,Complex.norm_conj,
     <-Complex.normSq_eq_norm_sq (conj z*u/((k:ℂ)+1)+v),Complex.normSq_add]
  simp only [Complex.normSq_div,Complex.normSq_mul,Complex.normSq_conj,hk1,h2]
  rw [Complex.normSq_eq_norm_sq z,Complex.normSq_eq_norm_sq u,Complex.normSq_eq_norm_sq v]
  field_simp
  ring
theorem zQgn {z:ℂ} (hz: ‖z‖ <1) (u v:ℂ):
    HasSum (fun k:ℕ=> ‖dco z u v k‖ ^2*((k:ℝ)+1))
      (‖u‖ ^2*(-Real.log (1- ‖z‖ ^2))+2*(conj z*u*conj v).re/(1- ‖z‖ ^2)+
        ‖v‖ ^2/(1- ‖z‖ ^2)^2):=by
  set t:ℝ:= ‖z‖ ^2 with ht
  have ht0:0<=t:=by positivity
  have ht1:t<1:=by
    have:=norm_nonneg z;rw [ht];nlinarith
  have h1:HasSum (fun k:ℕ=>t^(k+1)/((k:ℝ)+1)) (-Real.log (1-t)):=by
    have:=Real.hasSum_pow_div_log_of_abs_lt_one (show |t| <1 by rw [abs_of_nonneg ht0];exact ht1)
    convert this using 1
  have h2:HasSum (fun k:ℕ=>t^k) (1-t)⁻¹:=hasSum_geometric_of_lt_one ht0 ht1
  have h3:HasSum (fun k:ℕ=>((k:ℝ)+1)*t^k) ((1-t)^2)⁻¹:=by
    have h4:=hasSum_coe_mul_geometric_of_norm_lt_one (𝕜:=ℝ) (show ‖t‖ <1 by
      rw [Real.norm_eq_abs,abs_of_nonneg ht0];exact ht1)
    have h5:=h4.add h2
    have e:(fun k:ℕ=>((k:ℝ)+1)*t^k)=fun k:ℕ=>(k:ℝ)*t^k+t^k:=by
      funext k;ring
    have hne:(1-t)≠0:=by linarith
    have e':((1-t)^2)⁻¹=t/(1-t)^2+(1-t)⁻¹:=by
      first | (field_simp;ring) | field_simp
    rw [e,e']
    exact h5
  have hsum:=((h1.mul_left (‖u‖ ^2)).add (h2.mul_left (2*(conj z*u*conj v).re))).add
    (h3.mul_left (‖v‖ ^2))
  have e1:(fun k:ℕ=> ‖dco z u v k‖ ^2*((k:ℝ)+1))=fun k:ℕ=>
      ‖u‖ ^2*(t^(k+1)/((k:ℝ)+1))+2*(conj z*u*conj v).re*t^k+
        ‖v‖ ^2*(((k:ℝ)+1)*t^k):=by
    funext k
    rw [zQf4,<-ht]
    ring
  have e2: ‖u‖ ^2*(-Real.log (1-t))+2*(conj z*u*conj v).re/(1-t)+
      ‖v‖ ^2/(1-t)^2= ‖u‖ ^2*(-Real.log (1-t))+
        2*(conj z*u*conj v).re*(1-t)⁻¹+ ‖v‖ ^2*((1-t)^2)⁻¹:=by ring
  rw [e1,e2]
  exact hsum
theorem zQgo {z:ℂ} (hz: ‖z‖ <1) (u v:ℂ):
    ‖z*conj u+conj v/(1-(‖z‖ :ℂ)^2)‖ ^2+ ‖(dlt z:ℂ)*conj u‖ ^2=
      ‖u‖ ^2*(-Real.log (1- ‖z‖ ^2))+2*(conj z*u*conj v).re/(1- ‖z‖ ^2)+
        ‖v‖ ^2/(1- ‖z‖ ^2)^2:=by
  have ht:=zQ1t hz
  have ht':=ht.ne'
  have hcast:(1-(‖z‖ :ℂ)^2)=((1- ‖z‖ ^2:ℝ):ℂ):=by push_cast;ring
  have hre:(z*conj u*conj (conj v/((1- ‖z‖ ^2:ℝ):ℂ))).re=
      (conj z*u*conj v).re/(1- ‖z‖ ^2):=by
    rw [map_div₀,Complex.conj_conj,Complex.conj_ofReal,<-mul_div_assoc,Complex.div_ofReal_re]
    congr 1
    rw [←Complex.conj_re]
    simp only [map_mul,Complex.conj_conj]
  have hd2:dlt z*dlt z=-Real.log (1- ‖z‖ ^2)- ‖z‖ ^2:=by rw [←sq];exact zQhv hz
  rw [hcast,<-Complex.normSq_eq_norm_sq (z*conj u+conj v/((1- ‖z‖ ^2:ℝ):ℂ)),
     <-Complex.normSq_eq_norm_sq ((dlt z:ℂ)*conj u),Complex.normSq_add]
  simp only [Complex.normSq_mul,Complex.normSq_conj,Complex.normSq_div,Complex.normSq_ofReal,hre]
  rw [Complex.normSq_eq_norm_sq z,Complex.normSq_eq_norm_sq u,Complex.normSq_eq_norm_sq v,hd2]
  field_simp
  ring
end OMA.PR
end
section
open MeasureTheory Filter Complex OMA.CL OMA.TR OMA.SR OMA.P_arxiv_2409_03687
open OMA.S_arxiv_2409_03687
open scoped Topology Nat ComplexConjugate Real
namespace OMA.PR
noncomputable local instance instMSUL (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUL (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {n:ℕ}
lemma zQ22:
 Continuous fun p:Matrix.unitaryGroup (Fin n) ℂ× ℂ=>characteristic p.1 p.2:=by
 unfold characteristic
 exact (continuous_const.sub (continuous_snd.smul
  ((continuous_subtype_val.comp continuous_fst).star))).matrix_det
lemma zQ2h (U:Matrix.unitaryGroup (Fin n) ℂ):Differentiable ℂ (characteristic U):=by
 unfold characteristic
 simp only [Matrix.det_apply]
 intro w
 refine DifferentiableAt.fun_sum fun σ _=>?_
 refine DifferentiableAt.const_smul ?_ _
 refine DifferentiableAt.fun_finsetProd fun i _=>?_
 simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
 fun_prop
lemma zQcw (U:Matrix.unitaryGroup (Fin n) ℂ) (z:ℂ):
 deriv (characteristic U) z=
      (2*π*Complex.I)⁻¹•∮ w in C(z,1),(1/(w-z)^2)•characteristic U w:=by
 rw [(zQ2h U).differentiableOn.deriv_eq_smul_circleIntegral one_pos,smul_smul,
  inv_mul_cancel₀ (by simp [Real.pi_ne_zero,Complex.I_ne_zero]),one_smul]
lemma zQs (z:ℂ):
    Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>deriv (characteristic U) z:=by
  simp_rw [zQcw]
  refine Continuous.const_smul ?_ ((2*π*Complex.I)⁻¹)
  unfold circleIntegral
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  have hne:∀ θ:ℝ,circleMap z 1 θ-z≠0:=by
    intro θ;rw [circleMap_sub_center];exact circleMap_ne_center one_ne_zero
  have h1:Continuous fun p:Matrix.unitaryGroup (Fin n) ℂ×ℝ=>
      characteristic p.1 (circleMap z 1 p.2):=
    zQ22.comp (continuous_fst.prodMk ((continuous_circleMap z 1).comp continuous_snd))
  have h2:Continuous fun θ:ℝ=>1/(circleMap z 1 θ-z)^2:=by
    refine Continuous.div continuous_const ((continuous_circleMap z 1).sub continuous_const |>.pow 2)
      fun θ=>pow_ne_zero _ (hne θ)
  simp only [Function.uncurry,deriv_circleMap]
  exact ((continuous_circleMap 0 1).comp continuous_snd |>.mul continuous_const).smul
    ((h2.comp continuous_snd).smul h1)
lemma zQ5k (g U:Matrix.unitaryGroup (Fin n) ℂ):
    characteristic (g*U*g⁻¹)=characteristic U:=by
  funext w
  unfold characteristic
  have hg:g.val*star g.val=1:=Matrix.mem_unitaryGroup_iff.mp g.2
  have hv:(g*U*g⁻¹).val=g.val*U.val*star g.val:=by
    simp [Matrix.UnitaryGroup.mul_val,Matrix.UnitaryGroup.inv_val]
  rw [hv,star_mul,star_mul,star_star]
  have e:(1:Matrix (Fin n) (Fin n) ℂ)-w•(g.val*(star U.val*star g.val))=
      g.val*(1-w•star U.val)*star g.val:=by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hg,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [e,Matrix.det_mul,Matrix.det_mul,mul_comm (g.val.det),mul_assoc,<-Matrix.det_mul,
    hg,Matrix.det_one,mul_one]
theorem zQcx {z:ℂ} (hz: ‖z‖ <1) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ))
 [IsProbabilityMeasure μ] (zQ8:μ.IsMulLeftInvariant) (h:ℂ->ℂ) (hh:Continuous h):
 ∫ U,h (deriv (characteristic U) z) ∂μ=∫ U,h (Complex.exp (Aser z U.val)*zQq z U.val) ∂μ:=by
 have hc1:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>h (deriv (characteristic U) z):=
  hh.comp (zQs z)
 have hc2:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>
  h (Complex.exp (Aser z U.val)*zQq z U.val):=
  hh.comp ((Complex.continuous_exp.comp (zQ3m hz)).mul (zQ1d hz))
 rw [OMA.Weyl.zQ4a n μ zQ8 _ hc1 (fun g U=>by simp only [zQ5k]),
  OMA.Weyl.zQ4a n μ zQ8 _ hc2 (fun g U=>by simp only [zQhx,zQ81])]
 congr 1
 refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _=>measurableSet_Ioo) fun θ _=>?_
 simp only [zQ5i hz θ]
end OMA.PR
end
section
open MeasureTheory Filter Complex OMA.CL OMA.TR OMA.SR OMA.P_arxiv_2409_03687
open OMA.S_arxiv_2409_03687
open scoped Topology Nat ComplexConjugate Real InnerProductSpace RealInnerProductSpace
namespace OMA.PR
noncomputable local instance instMSUM (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUM (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {n:ℕ}
noncomputable def pairMap (z:ℂ) (U:Matrix.unitaryGroup (Fin n) ℂ):E2:=
 zQl (Aser z U.val) (zQq z U.val)
lemma zQ1e {z:ℂ} (hz: ‖z‖ <1):Continuous (pairMap (n:=n) z):=
 zQ4k.comp ((zQ3m hz).prodMk (zQ1d hz))
noncomputable def AK (z:ℂ) (K:ℕ) (U:Matrix (Fin n) (Fin n) ℂ):ℂ:=
 ∑ k∈Finset.range K,αc z k*conj ((U^(k+1)).trace)
noncomputable def BK (z:ℂ) (K:ℕ) (U:Matrix (Fin n) (Fin n) ℂ):ℂ:=
 ∑ k∈Finset.range K,βc z k*conj ((U^(k+1)).trace)
lemma zQf5 (z u v:ℂ) (K:ℕ) (U:Matrix (Fin n) (Fin n) ℂ):
 ⟪zQl (AK z K U) (BK z K U),zQl u v⟫_ℝ=lin (fun j:Fin K=>dco z u v j) (trv K U):=by
 rw [zQ3n]
 simp only [zQl,WithLp.ofLp_toLp,AK,BK,lin,trv,dco]
 rw [←Complex.add_re,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,
  Finset.sum_range]
 congr 1
 refine Finset.sum_congr rfl fun j _=>?_
 simp only [map_mul,Complex.conj_conj]
 ring
lemma zQay (a b:ℝ):
    ‖Complex.exp ((a:ℂ)*Complex.I)-Complex.exp ((b:ℂ)*Complex.I)‖ <= |a-b| :=by
  have h:=OMA.Ty.zQc8 1 (a-b)
  simp only [OMA.Ty.R,OMA.Ty.P,Finset.range_one,Finset.sum_singleton,pow_zero,
    Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,pow_one] at h
  have e:Complex.exp ((a:ℂ)*Complex.I)-Complex.exp ((b:ℂ)*Complex.I)=
      Complex.exp ((b:ℂ)*Complex.I)*(Complex.exp (((a-b:ℝ):ℂ)*Complex.I)-1):=by
    rw [mul_sub,<-Complex.exp_add,mul_one];push_cast;ring_nf
  rw [e,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact h
lemma zQaz {f:ℕ->ℂ} (hf:Summable f) {K:ℕ} (hK:K<=n):
 ∑' k,f k-∑ k∈Finset.range K,f k=∑ k∈Finset.Ico K n,f k+∑' k,f (k+n):=by
 rw [←hf.sum_add_tsum_nat_add n,Finset.sum_Ico_eq_sub _ hK]
 ring
lemma zQ83 {z:ℂ} (hz: ‖z‖ <1) {f:ℕ->ℂ} (hfb:∀ k, ‖f k‖ <=n* ‖z‖ ^k):
    ‖∑' k,f (k+n)‖ <=n* ‖z‖ ^n/(1- ‖z‖):=by
  have hs:Summable fun k:ℕ=>(n:ℝ)* ‖z‖ ^(k+n):=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (n* ‖z‖ ^n)).congr fun k=>by
      rw [pow_add];ring
  calc ‖∑' k,f (k+n)‖ <=∑' k,(n:ℝ)* ‖z‖ ^(k+n):=
        tsum_of_norm_bounded hs.hasSum fun k=>hfb (k+n)
    _ = n * ‖z‖ ^n/(1- ‖z‖):=by
        rw [show (fun k:ℕ=>(n:ℝ)* ‖z‖ ^(k+n))=fun k=>(n* ‖z‖ ^n)* ‖z‖ ^k by
          funext k;rw [pow_add];ring,tsum_mul_left,tsum_geometric_of_lt_one (norm_nonneg z) hz]
        ring
lemma zQb0 {g:ℕ->ℝ} (hg0:∀ k,0<=g k) (hg:Summable g) (K:ℕ):
    ∑ k∈Finset.Ico K n,g k<=∑' k,g (k+K):=by
  rcases le_total K n with hKn | hKn
  · rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k∈Finset.range (n-K),g (K+k)=∑ k∈Finset.range (n-K),g (k+K):=by
          simp_rw [add_comm K]
      _<=∑' k,g (k+K):=Summable.sum_le_tsum _ (fun k _=>hg0 _) ((summable_nat_add_iff K).mpr hg)
  · rw [Finset.Ico_eq_empty_of_le hKn,Finset.sum_empty]
    exact tsum_nonneg fun k=>hg0 _
end OMA.PR
end
section
open MeasureTheory Filter Complex OMA.CL OMA.TR OMA.SR OMA.P_arxiv_2409_03687
open OMA.S_arxiv_2409_03687
open scoped Topology Nat ComplexConjugate Real InnerProductSpace RealInnerProductSpace
namespace OMA.PR
noncomputable local instance instMSUN (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUN (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {n:ℕ}
noncomputable def Sval (z u v:ℂ):ℝ:=
 ‖u‖ ^2*(-Real.log (1- ‖z‖ ^2))+2*(conj z*u*conj v).re/(1- ‖z‖ ^2)+
  ‖v‖ ^2/(1- ‖z‖ ^2)^2
lemma zQf6 (z:ℂ) (k:ℕ): ‖αc z k‖ *((k:ℝ)+1)= ‖z‖ ^(k+1):=by
 unfold αc
 rw [norm_neg,norm_div,norm_pow,show ((k:ℂ)+1)=(((k:ℝ)+1:ℝ):ℂ) by push_cast;ring,
  Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
 field_simp
noncomputable def gα (z:ℂ) (k:ℕ):ℝ:= ‖αc z k‖ ^2*((k:ℝ)+1)
noncomputable def gβ (z:ℂ) (k:ℕ):ℝ:= ‖βc z k‖ ^2*((k:ℝ)+1)
lemma zQ9b {z:ℂ} (hz: ‖z‖ <1):Summable (gα z):=by
  refine Summable.of_nonneg_of_le (fun k=>by unfold gα;positivity) (fun k=>?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  unfold gα
  have h1:=zQf6 z k
  have h2:=zQ4p z k
  have h0:0<= ‖αc z k‖ :=norm_nonneg _
  have hz0:0<= ‖z‖ :=norm_nonneg _
  calc ‖αc z k‖ ^2*((k:ℝ)+1)= ‖αc z k‖ *(‖αc z k‖ *((k:ℝ)+1)):=by ring
    _= ‖αc z k‖ * ‖z‖ ^(k+1):=by rw [h1]
    _<= ‖z‖ ^(k+1)* ‖z‖ ^(k+1):=mul_le_mul_of_nonneg_right h2 (pow_nonneg hz0 _)
    _ ≤ 1* ‖z‖ ^k:=by
        have h4: ‖z‖ ^(k+1)<=1:=pow_le_one₀ hz0 hz.le
        have h5: ‖z‖ ^(k+1)<= ‖z‖ ^k:=pow_le_pow_of_le_one hz0 hz.le (Nat.le_succ k)
        exact mul_le_mul h4 h5 (pow_nonneg hz0 _) zero_le_one
    _= ‖z‖ ^k:=one_mul _
lemma zQ9c {z:ℂ} (hz: ‖z‖ <1):Summable (gβ z):=by
 have hr: ‖‖z‖ ^2‖ <1:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have:=norm_nonneg z;nlinarith
 have h1:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 hr
 have h2:=summable_geometric_of_lt_one (by positivity:(0:ℝ)<= ‖z‖ ^2)
  (by have:=norm_nonneg z;nlinarith: ‖z‖ ^2<1)
 refine (h1.add h2).congr fun k=>?_
 unfold gβ βc
 rw [norm_neg,norm_pow]
 ring
lemma zQ85 {g:ℕ->ℝ} (hg:Summable g):
 Tendsto (fun K=>∑' k,g (k+K)) atTop (𝓝 0):=tendsto_sum_nat_add g
lemma zQa1 (a b a' b' u v:ℂ):
    |⟪zQl a b,zQl u v⟫_ℝ-⟪zQl a' b',zQl u v⟫_ℝ| <= ‖u‖ * ‖a-a'‖ + ‖v‖ * ‖b-b'‖ :=by
  rw [zQ3n,zQ3n]
  simp only [zQl,WithLp.ofLp_toLp]
  have e:(u*conj a).re+(v*conj b).re-((u*conj a').re+(v*conj b').re)=
      (u*conj (a-a')).re+(v*conj (b-b')).re:=by
    simp only [map_sub,mul_sub,Complex.sub_re];ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul,Complex.norm_conj]
  · refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul,Complex.norm_conj]
lemma L1_A {z:ℂ} (hz: ‖z‖ <1) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) {K:ℕ} (hK:K<=n) {ε:ℝ} (hε:0<ε):
    ∫ U, ‖Aser z U.val-AK z K U.val‖ ∂μ<=
      ε/2+(∑' k,gα z (k+K))/(2*ε)+n* ‖z‖ ^n/(1- ‖z‖):=by
  have hpt:∀ U:Matrix.unitaryGroup (Fin n) ℂ, ‖Aser z U.val-AK z K U.val‖ <=
      ‖∑ k∈Finset.Ico K n,αc z k*conj ((U.val^(k+1)).trace)‖ +n* ‖z‖ ^n/(1- ‖z‖):=by
    intro U
    unfold Aser AK
    rw [zQaz (zQgk hz U.2) hK]
    refine (norm_add_le _ _).trans (add_le_add le_rfl (zQ83 hz
      (f:=fun k=>αc z k*conj ((U.val^(k+1)).trace)) fun k=>?_))
    rw [norm_mul,Complex.norm_conj]
    calc ‖αc z k‖ * ‖(U.val^(k+1)).trace‖ <= ‖z‖ ^(k+1)*n:=
          mul_le_mul (zQ4p z k) (zQ12 U.2 _) (norm_nonneg _) (by positivity)
      _ ≤ n * ‖z‖ ^k:=by
          rw [pow_succ]
          have h1: ‖z‖ <=1:=hz.le
          have:=mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg z) k)) (Nat.cast_nonneg n:(0:ℝ)<=n)
          linarith [this]
  have hc1:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=> ‖Aser z U.val-AK z K U.val‖ :=by
    unfold AK
    exact ((zQ3m hz).sub (continuous_finsetSum _ fun k _=>continuous_const.mul
      (Complex.continuous_conj.comp (zQo _)))).norm
  have hc2:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      ‖∑ k∈Finset.Ico K n,αc z k*conj ((U.val^(k+1)).trace)‖ :=
    (continuous_finsetSum _ fun k _=>continuous_const.mul
      (Complex.continuous_conj.comp (zQo _))).norm
  calc ∫ U, ‖Aser z U.val-AK z K U.val‖ ∂μ
      ≤ ∫ U,(‖∑ k∈Finset.Ico K n,αc z k*conj ((U.val^(k+1)).trace)‖ +
          n* ‖z‖ ^n/(1- ‖z‖)) ∂μ:=
        integral_mono (zQ5 μ hc1)
          ((zQ5 μ hc2).add (integrable_const _)) hpt
    _ = ∫ U, ‖∑ k∈Finset.Ico K n,αc z k*conj ((U.val^(k+1)).trace)‖ ∂μ+
          n* ‖z‖ ^n/(1- ‖z‖):=by
        rw [integral_add (zQ5 μ hc2) (integrable_const _),integral_const]
        simp
    _ ≤ (ε/2+(∑ k∈Finset.Ico K n, ‖αc z k‖ ^2*((k:ℝ)+1))/(2*ε))+
          n* ‖z‖ ^n/(1- ‖z‖):=by
        gcongr
        exact zQhy μ zQ8 _ (fun k hk=>by have:=(Finset.mem_Ico.mp hk).2;omega) _ hε
    _ ≤ ε/2+(∑' k,gα z (k+K))/(2*ε)+n* ‖z‖ ^n/(1- ‖z‖):=by
        gcongr
        exact zQb0 (fun k=>by unfold gα;positivity) (zQ9b hz) K
lemma L1_B {z:ℂ} (hz: ‖z‖ <1) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) {K:ℕ} (hK:K<=n) {ε:ℝ} (hε:0<ε):
    ∫ U, ‖zQq z U.val-BK z K U.val‖ ∂μ<=
      ε/2+(∑' k,gβ z (k+K))/(2*ε)+n* ‖z‖ ^n/(1- ‖z‖):=by
  have hpt:∀ U:Matrix.unitaryGroup (Fin n) ℂ, ‖zQq z U.val-BK z K U.val‖ <=
      ‖∑ k∈Finset.Ico K n,βc z k*conj ((U.val^(k+1)).trace)‖ +n* ‖z‖ ^n/(1- ‖z‖):=by
    intro U
    unfold zQq BK
    rw [zQaz (zQgl hz U.2) hK]
    refine (norm_add_le _ _).trans (add_le_add le_rfl (zQ83 hz
      (f:=fun k=>βc z k*conj ((U.val^(k+1)).trace)) fun k=>?_))
    rw [norm_mul,Complex.norm_conj]
    calc ‖βc z k‖ * ‖(U.val^(k+1)).trace‖ <= ‖z‖ ^k*n:=
          mul_le_mul (zQ6i z k) (zQ12 U.2 _) (norm_nonneg _) (by positivity)
      _=n* ‖z‖ ^k:=by ring
  have hc1:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=> ‖zQq z U.val-BK z K U.val‖ :=by
    unfold BK
    exact ((zQ1d hz).sub (continuous_finsetSum _ fun k _=>continuous_const.mul
      (Complex.continuous_conj.comp (zQo _)))).norm
  have hc2:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      ‖∑ k∈Finset.Ico K n,βc z k*conj ((U.val^(k+1)).trace)‖ :=
    (continuous_finsetSum _ fun k _=>continuous_const.mul
      (Complex.continuous_conj.comp (zQo _))).norm
  calc ∫ U, ‖zQq z U.val-BK z K U.val‖ ∂μ
      ≤ ∫ U,(‖∑ k∈Finset.Ico K n,βc z k*conj ((U.val^(k+1)).trace)‖ +
          n* ‖z‖ ^n/(1- ‖z‖)) ∂μ:=
        integral_mono (zQ5 μ hc1)
          ((zQ5 μ hc2).add (integrable_const _)) hpt
    _ = ∫ U, ‖∑ k∈Finset.Ico K n,βc z k*conj ((U.val^(k+1)).trace)‖ ∂μ+
          n* ‖z‖ ^n/(1- ‖z‖):=by
        rw [integral_add (zQ5 μ hc2) (integrable_const _),integral_const]
        simp
    _ ≤ (ε/2+(∑ k∈Finset.Ico K n, ‖βc z k‖ ^2*((k:ℝ)+1))/(2*ε))+
          n* ‖z‖ ^n/(1- ‖z‖):=by
        gcongr
        exact zQhy μ zQ8 _ (fun k hk=>by have:=(Finset.mem_Ico.mp hk).2;omega) _ hε
    _ ≤ ε/2+(∑' k,gβ z (k+K))/(2*ε)+n* ‖z‖ ^n/(1- ‖z‖):=by
        gcongr
        exact zQb0 (fun k=>by unfold gβ;positivity) (zQ9c hz) K
end OMA.PR
end
section
open MeasureTheory Filter Complex OMA.CL OMA.TR OMA.SR OMA.P_arxiv_2409_03687
open OMA.S_arxiv_2409_03687
open scoped Topology Nat ComplexConjugate Real InnerProductSpace RealInnerProductSpace
namespace OMA.PR
noncomputable local instance instMSUO (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUO (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
lemma zQ70 {z:ℂ} (hz: ‖z‖ <1) (u v:ℂ):
    Tendsto (fun K:ℕ=>Complex.exp (-(((∑ j:Fin K, ‖dco z u v j‖ ^2*((j:ℝ)+1))/4:ℝ):ℂ)))
      atTop (𝓝 (Complex.exp (-((Sval z u v/4:ℝ):ℂ)))):=by
  have h1:=(zQgn hz u v).tendsto_sum_nat
  have h2:Tendsto (fun K:ℕ=>∑ j:Fin K, ‖dco z u v j‖ ^2*((j:ℝ)+1)) atTop
      (𝓝 (Sval z u v)):=by
    refine h1.congr fun K=>?_
    exact (Fin.sum_univ_eq_sum_range (fun j=> ‖dco z u v j‖ ^2*((j:ℝ)+1)) K).symm
  have hc:Continuous fun x:ℝ=>Complex.exp (-((x/4:ℝ):ℂ)):=by fun_prop
  exact (hc.tendsto _).comp h2
theorem zQ6j {z:ℂ} (hz: ‖z‖ <1)
    (μ:(n:ℕ)->Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ n,IsProbabilityMeasure (μ n)]
    (zQ8:∀ n,(μ n).IsMulLeftInvariant) (u v:ℂ):
    Tendsto (fun n=>∫ U,Complex.exp ((⟪pairMap z U,zQl u v⟫_ℝ:ℂ)*Complex.I) ∂(μ n)) atTop
      (𝓝 (Complex.exp (-((Sval z u v/4:ℝ):ℂ)))):=by
  rw [Metric.tendsto_atTop]
  intro η hη
  set C:ℝ:= ‖u‖ + ‖v‖ +1 with hC
  have hC0:0<C:=by positivity
  set ε:ℝ:=η/(16*C) with hεdef
  have hε0:0<ε:=by positivity
  obtain ⟨K1,hK1⟩:=(Metric.tendsto_atTop.mp (zQ85 (zQ9b hz))) (ε^2) (by positivity)
  obtain ⟨K2,hK2⟩:=(Metric.tendsto_atTop.mp (zQ85 (zQ9c hz))) (ε^2) (by positivity)
  obtain ⟨K3,hK3⟩:=Metric.tendsto_atTop.mp (zQ70 hz u v) (η/4) (by positivity)
  set K:=max K1 (max K2 K3) with zQq4
  have hlin:=zQ6z μ zQ8 (fun j:Fin K=>dco z u v j)
  rw [OMA.PR.zQ8z] at hlin
  obtain ⟨N1,hN1⟩:=Metric.tendsto_atTop.mp hlin (η/4) (by positivity)
  have zQnv:Tendsto (fun n:ℕ=>(n:ℝ)* ‖z‖ ^n/(1- ‖z‖)) atTop (𝓝 0):=by
    have:=(tendsto_self_mul_const_pow_of_lt_one (norm_nonneg z) hz).div_const (1- ‖z‖)
    simpa using this
  obtain ⟨N2,hN2⟩:=Metric.tendsto_atTop.mp zQnv ε hε0
  refine ⟨max (max N1 N2) K,fun n hn=>?_⟩
  have hn1:N1<=n:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2:N2<=n:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hKn:K<=n:=le_trans (le_max_right _ _) hn
  have hTα:∑' k,gα z (k+K)<=ε^2:=by
    have:=hK1 K (le_max_left _ _)
    rw [Real.dist_eq,sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hTβ:∑' k,gβ z (k+K)<=ε^2:=by
    have:=hK2 K (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq,sub_zero] at this
    exact (le_abs_self _).trans this.le
  have htl:(n:ℝ)* ‖z‖ ^n/(1- ‖z‖)<=ε:=by
    have:=hN2 n hn2
    rw [Real.dist_eq,sub_zero] at this
    exact (le_abs_self _).trans this.le
  set ψ:=∫ U,Complex.exp ((lin (fun j:Fin K=>dco z u v j) (trv K U.val):ℂ)*Complex.I) ∂(μ n)
    with hψ
  have zQk7:Continuous fun t:Fin K->ℂ=>
      Complex.exp ((lin (fun j:Fin K=>dco z u v j) t:ℂ)*Complex.I):=by
    unfold lin;fun_prop
  have hψ':ψ=∫ t,Complex.exp ((lin (fun j:Fin K=>dco z u v j) t:ℂ)*Complex.I) ∂zQ33 K (μ n):=by
    rw [hψ,zQ33,integral_map (zQ1n K (μ n)) zQk7.aestronglyMeasurable]
  have hA:=L1_A hz (μ n) (zQ8 n) hKn hε0
  have hB:=L1_B hz (μ n) (zQ8 n) hKn hε0
  have hcA:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=> ‖Aser z U.val-AK z K U.val‖ :=by
    unfold AK
    exact ((zQ3m hz).sub (continuous_finset_sum _ fun k _=>continuous_const.mul
      (Complex.continuous_conj.comp (zQo _)))).norm
  have hcB:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=> ‖zQq z U.val-BK z K U.val‖ :=by
    unfold BK
    exact ((zQ1d hz).sub (continuous_finset_sum _ fun k _=>continuous_const.mul
      (Complex.continuous_conj.comp (zQo _)))).norm
  have hcP:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      Complex.exp ((⟪pairMap z U,zQl u v⟫_ℝ:ℂ)*Complex.I):=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((zQ1e hz).inner continuous_const)).mul continuous_const)
  have hcL:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      Complex.exp ((lin (fun j:Fin K=>dco z u v j) (trv K U.val):ℂ)*Complex.I):=
    zQk7.comp ((zQ3t K n).comp continuous_subtype_val)
  have h1 : ‖∫ U,Complex.exp ((⟪pairMap z U,zQl u v⟫_ℝ:ℂ)*Complex.I) ∂(μ n)-ψ‖ <=
      ‖u‖ *(2*ε)+ ‖v‖ *(2*ε):=by
    rw [hψ,<-integral_sub (zQ1o (μ n) hcP) (zQ1o (μ n) hcL)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ U, ‖Complex.exp ((⟪pairMap z U,zQl u v⟫_ℝ:ℂ)*Complex.I)-
          Complex.exp ((lin (fun j:Fin K=>dco z u v j) (trv K U.val):ℂ)*Complex.I)‖ ∂(μ n)
        ≤ ∫ U,(‖u‖ * ‖Aser z U.val-AK z K U.val‖ + ‖v‖ * ‖zQq z U.val-BK z K U.val‖) ∂(μ n):=by
          refine integral_mono (zQ5 (μ n) (hcP.sub hcL).norm)
            (((zQ5 (μ n) hcA).const_mul _).add
              ((zQ5 (μ n) hcB).const_mul _)) fun U=>?_
          refine (zQay _ _).trans ?_
          rw [←zQf5 z u v K U.val]
          exact zQa1 _ _ _ _ u v
      _ = ‖u‖ *∫ U, ‖Aser z U.val-AK z K U.val‖ ∂(μ n)+
            ‖v‖ *∫ U, ‖zQq z U.val-BK z K U.val‖ ∂(μ n):=by
          rw [integral_add (((zQ5 (μ n) hcA).const_mul _))
            ((zQ5 (μ n) hcB).const_mul _),integral_const_mul,
            integral_const_mul]
      _ ≤ ‖u‖ *(2*ε)+ ‖v‖ *(2*ε):=by
          have hA':∫ U, ‖Aser z U.val-AK z K U.val‖ ∂(μ n)<=2*ε:=by
            refine hA.trans ?_
            have:(∑' k,gα z (k+K))/(2*ε)<=ε/2:=by
              rw [div_le_iff₀ (by positivity)];nlinarith
            linarith
          have hB':∫ U, ‖zQq z U.val-BK z K U.val‖ ∂(μ n)<=2*ε:=by
            refine hB.trans ?_
            have:(∑' k,gβ z (k+K))/(2*ε)<=ε/2:=by
              rw [div_le_iff₀ (by positivity)];nlinarith
            linarith
          gcongr
  have h2: ‖ψ-Complex.exp (-(((∑ j:Fin K, ‖dco z u v j‖ ^2*((j:ℝ)+1))/4:ℝ):ℂ))‖ <η/4:=by
    rw [hψ',<-dist_eq_norm];exact hN1 n hn1
  have h3: ‖Complex.exp (-(((∑ j:Fin K, ‖dco z u v j‖ ^2*((j:ℝ)+1))/4:ℝ):ℂ))-
      Complex.exp (-((Sval z u v/4:ℝ):ℂ))‖ <η/4:=by
    rw [←dist_eq_norm]
    exact hK3 K (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [dist_eq_norm]
  set X1:ℂ:=∫ U,Complex.exp ((⟪pairMap z U,zQl u v⟫_ℝ:ℂ)*Complex.I) ∂(μ n)-ψ with hX1
  set X2:ℂ:=ψ-Complex.exp (-(((∑ j:Fin K, ‖dco z u v j‖ ^2*((j:ℝ)+1))/4:ℝ):ℂ))
    with hX2
  set X3:ℂ:=Complex.exp (-(((∑ j:Fin K, ‖dco z u v j‖ ^2*((j:ℝ)+1))/4:ℝ):ℂ))-
      Complex.exp (-((Sval z u v/4:ℝ):ℂ)) with hX3
  have zQ2c: ‖X1+X2+X3‖ <= ‖X1‖ + ‖X2‖ + ‖X3‖ :=norm_add₃_le
  rw [hX1,hX2,hX3] at zQ2c
  simp only [sub_add_sub_cancel] at zQ2c
  have hCε: ‖u‖ *(2*ε)+ ‖v‖ *(2*ε)<=η/8:=by
    have h1':(‖u‖ + ‖v‖)*(2*ε)<=C*(2*ε):=by
      gcongr;linarith
    have hC':C*(2*ε)=η/8:=by rw [hεdef];field_simp;ring
    linarith
  linarith
lemma zQcy {z:ℂ} (hz: ‖z‖ <1) (u v:ℂ) (w:ℂ× ℂ):
 ⟪zQ2u z w,zQl u v⟫_ℝ=
      ((z*conj u+conj v/(1-(‖z‖ :ℂ)^2))*w.1).re+(((dlt z:ℂ)*conj u)*w.2).re:=by
 have hr:conj (1-(‖z‖ :ℂ)^2)=1-(‖z‖ :ℂ)^2:=by
  simp [map_sub,map_pow,Complex.conj_ofReal]
 rw [zQ2u,zQ3n]
 simp only [zQl,WithLp.ofLp_toLp]
 rw [←Complex.conj_re (u*_),<-Complex.conj_re (v*_)]
 simp only [map_mul,map_add,map_div₀,Complex.conj_conj,Complex.conj_ofReal,hr]
 simp only [add_mul,mul_add,Complex.add_re]
 ring_nf
theorem zQb1 {z:ℂ} (hz: ‖z‖ <1) (u v:ℂ):
 ∫ w,Complex.exp ((⟪zQ2u z w,zQl u v⟫_ℝ:ℂ)*Complex.I) ∂gam=
   Complex.exp (-((Sval z u v/4:ℝ):ℂ)):=by
 set c1:ℂ:=z*conj u+conj v/(1-(‖z‖ :ℂ)^2)
 set c2:ℂ:=(dlt z:ℂ)*conj u
 have e:∀ w:ℂ× ℂ,Complex.exp ((⟪zQ2u z w,zQl u v⟫_ℝ:ℂ)*Complex.I)=
  Complex.exp ((((c1*w.1).re:ℝ):ℂ)*Complex.I)*Complex.exp ((((c2*w.2).re:ℝ):ℂ)*Complex.I):=by
  intro w
  rw [zQcy hz,<-Complex.exp_add]
  congr 1
  push_cast;ring
 simp_rw [e]
 rw [gam,integral_prod_mul (fun x:ℂ=>Complex.exp ((((c1*x).re:ℝ):ℂ)*Complex.I))
  (fun y:ℂ=>Complex.exp ((((c2*y).re:ℝ):ℂ)*Complex.I)),zQ6h,zQ6h,
    <-Complex.exp_add]
 congr 1
 have hc:=zQgo hz u v
 rw [Sval,<-hc]
 push_cast
 ring
end OMA.PR
end
section
open MeasureTheory Filter Complex OMA.CL OMA.TR OMA.SR OMA.P_arxiv_2409_03687
open OMA.S_arxiv_2409_03687
open scoped Topology Nat ComplexConjugate Real InnerProductSpace RealInnerProductSpace
namespace OMA.PR
noncomputable local instance instMSUQ (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUQ (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {n:ℕ}
lemma zQ2q (z:ℂ):Continuous (zQ2u z):=by
 unfold zQ2u
 exact zQ4k.comp (((continuous_const.mul continuous_fst).add
  (continuous_const.mul continuous_snd)).prodMk (continuous_fst.div_const _))
noncomputable def Φe (x:E2):ℂ:=Complex.exp (WithLp.ofLp x).1*(WithLp.ofLp x).2
lemma zQ1i:Continuous Φe:=by
 unfold Φe
 have h:=(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).continuous
 exact (Complex.continuous_exp.comp (continuous_fst.comp h)).mul (continuous_snd.comp h)
lemma zQhz (a b:ℂ):Φe (zQl a b)=Complex.exp a*b:=rfl
noncomputable def zQ86 {z:ℂ} (hz: ‖z‖ <1) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ))
 [IsProbabilityMeasure μ]:ProbabilityMeasure E2:=
 ⟨μ.map (pairMap z),Measure.isProbabilityMeasure_map (zQ1e hz).measurable.aemeasurable⟩
noncomputable def zQgp (z:ℂ):ProbabilityMeasure E2:=
 ⟨gam.map (zQ2u z),Measure.isProbabilityMeasure_map (zQ2q z).measurable.aemeasurable⟩
lemma zQf7 (t:E2):zQl (WithLp.ofLp t).1 (WithLp.ofLp t).2=t:=by
 show WithLp.toLp 2 ((WithLp.ofLp t).1,(WithLp.ofLp t).2)=t
 rw [Prod.mk.eta,WithLp.toLp_ofLp]
theorem zQe5 {z:ℂ} (hz: ‖z‖ <1)
    (μ:(n:ℕ)->Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ n,IsProbabilityMeasure (μ n)]
    (zQ8:∀ n,(μ n).IsMulLeftInvariant):
    Tendsto (fun n=>zQ86 hz (μ n)) atTop (𝓝 (zQgp z)):=by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  rw [←zQf7 t]
  have h1:∀ n,charFun ((zQ86 hz (μ n):ProbabilityMeasure E2):Measure E2)
      (zQl (WithLp.ofLp t).1 (WithLp.ofLp t).2)=
      ∫ U,Complex.exp ((⟪pairMap z U,zQl (WithLp.ofLp t).1 (WithLp.ofLp t).2⟫_ℝ:ℂ)*
        Complex.I) ∂(μ n):=by
    intro n
    rw [charFun_apply]
    change ∫ x,Complex.exp ((⟪x,_⟫_ℝ:ℂ)*Complex.I) ∂((μ n).map (pairMap z))=_
    rw [integral_map (zQ1e hz).measurable.aemeasurable
      (by fun_prop:Continuous fun x:E2=>
        Complex.exp ((⟪x,zQl (WithLp.ofLp t).1 (WithLp.ofLp t).2⟫_ℝ:ℂ)*Complex.I)).aestronglyMeasurable]
  have h2:charFun ((zQgp z:ProbabilityMeasure E2):Measure E2)
      (zQl (WithLp.ofLp t).1 (WithLp.ofLp t).2)=
      Complex.exp (-((Sval z (WithLp.ofLp t).1 (WithLp.ofLp t).2/4:ℝ):ℂ)):=by
    rw [charFun_apply]
    change ∫ x,Complex.exp ((⟪x,_⟫_ℝ:ℂ)*Complex.I) ∂(gam.map (zQ2u z))=_
    rw [integral_map (zQ2q z).measurable.aemeasurable
      (by fun_prop:Continuous fun x:E2=>
        Complex.exp ((⟪x,zQl (WithLp.ofLp t).1 (WithLp.ofLp t).2⟫_ℝ:ℂ)*Complex.I)).aestronglyMeasurable,
      zQb1 hz]
  simp_rw [h1,h2]
  exact zQ6j hz μ zQ8 _ _
theorem zQe6 {z:ℂ} (hz: ‖z‖ <1) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ))
 [IsProbabilityMeasure μ] (zQ8:μ.IsMulLeftInvariant):
 μ.map (fun U=>deriv (characteristic U) z)=(μ.map (pairMap z)).map Φe:=by
 have hm1:AEMeasurable (fun U:Matrix.unitaryGroup (Fin n) ℂ=>deriv (characteristic U) z) μ:=
  (zQs z).measurable.aemeasurable
 have hm2:Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>Φe (pairMap z U):=
  zQ1i.comp (zQ1e hz)
 rw [Measure.map_map zQ1i.measurable (zQ1e hz).measurable]
 haveI:IsProbabilityMeasure (μ.map fun U=>deriv (characteristic U) z):=
  Measure.isProbabilityMeasure_map hm1
 haveI:IsProbabilityMeasure (μ.map (Φe∘pairMap z)):=
  Measure.isProbabilityMeasure_map hm2.measurable.aemeasurable
 refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f=>?_
 rw [integral_map hm1 f.continuous.aestronglyMeasurable,
  integral_map (show AEMeasurable (Φe∘pairMap z) μ from hm2.measurable.aemeasurable)
     f.continuous.aestronglyMeasurable]
 apply Complex.ofReal_injective
 rw [←integral_complex_ofReal,<-integral_complex_ofReal]
 have:=zQcx hz μ zQ8 (fun y=>((f y:ℝ):ℂ)) (Complex.continuous_ofReal.comp f.continuous)
 simpa [Function.comp,zQhz,pairMap] using this
noncomputable def zQgq (z:ℂ) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]:
 ProbabilityMeasure ℂ:=
 ⟨μ.map (fun U=>deriv (characteristic U) z),
  Measure.isProbabilityMeasure_map (zQs z).measurable.aemeasurable⟩
noncomputable def zQe7 (z:ℂ):ProbabilityMeasure ℂ:=
 ⟨gam.map (Xlim z),Measure.isProbabilityMeasure_map (zQ2j z).aemeasurable⟩
theorem zQf8 {z:ℂ} (hz: ‖z‖ <1)
 (μ:(n:ℕ)->Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ n,IsProbabilityMeasure (μ n)]
 (zQ8:∀ n,(μ n).IsMulLeftInvariant):
 Tendsto (fun n=>zQgq z (μ n)) atTop (𝓝 (zQe7 z)):=by
 have h:=ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (zQe5 hz μ zQ8)
  zQ1i
 have e1:∀ n,zQgq z (μ n)=(zQ86 hz (μ n)).map zQ1i.measurable.aemeasurable:=by
  intro n
  apply Subtype.ext
  change (μ n).map (fun U=>deriv (characteristic U) z)=
   ((zQ86 hz (μ n):ProbabilityMeasure E2):Measure E2).map Φe
  rw [zQe6 hz (μ n) (zQ8 n)]
  rfl
 have e2:zQe7 z=(zQgp z).map zQ1i.measurable.aemeasurable:=by
  apply Subtype.ext
  change gam.map (Xlim z)=(gam.map (zQ2u z)).map Φe
  rw [Measure.map_map zQ1i.measurable (zQ2q z).measurable]
  congr 1
 rw [show (fun n=>zQgq z (μ n))=
  fun n=>(zQ86 hz (μ n)).map zQ1i.measurable.aemeasurable from funext e1,e2]
 exact h
end OMA.PR
end
section
open MeasureTheory Filter Complex OMA.P_arxiv_2409_03687
open OMA.S_arxiv_2409_03687
open scoped Topology InnerProductSpace RealInnerProductSpace
namespace OMA.P_arxiv_2409_03687
noncomputable local instance instMSUA (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUA (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
def zQ5w (z:ℂ) (q:ℝ):Prop:=
  ∃ C : ℝ,∃ N0:ℕ,∀ n≥N0,∀ μ:Measure (Matrix.unitaryGroup (Fin n) ℂ),IsProbabilityMeasure μ->
    μ.IsMulLeftInvariant->
      Integrable (fun U=> ‖deriv (characteristic U) z‖ ^q) μ∧
        ∫ U, ‖deriv (characteristic U) z‖ ^q ∂μ<=C
theorem zQi0 (hA:∀ z:ℂ, ‖z‖ <1->∀ q:ℝ,-2<q->zQ5w z q):
    ∀ (μ:(n:ℕ)->Measure (UGroup n)),
      (∀ n,IsProbabilityMeasure (μ n))->
      (∀ n,Measure.IsMulLeftInvariant (μ n))->
      ∀ (z s:ℂ), ‖z‖ <1->-1<s.re->
        let t:ℂ:=(‖z‖ :ℂ)^2
        (∀ᶠ n:ℕ in atTop,Integrable (derivativePower z s) (μ n))∧
        Tendsto (fun n:ℕ=>∫ U:UGroup n,derivativePower z s U ∂(μ n)) atTop
          (𝓝 (Complex.exp (-(s^2*t))*Complex.Gamma (s+1)/
            Complex.cpow (1-t) (s^2+2*s)*kummerAtOne (s+1) (s^2*t))):=by
  intro μ zQk8 zQ8 z s hz hs
  haveI:=zQk8
  intro t
  set q₁:ℝ:=s.re-1 with hq₁
  set q₂:ℝ:=2*s.re+1 with hq₂
  have h₁:q₁<2*s.re:=by rw [hq₁];linarith
  have h₂:2*s.re<q₂:=by rw [hq₂];linarith
  have hq₁':-2<q₁:=by rw [hq₁];linarith
  have hq₂':-2<q₂:=by rw [hq₂];linarith
  obtain ⟨C₁,N₁,hC₁⟩:=hA z hz q₁ hq₁'
  obtain ⟨C₂,N₂,hC₂⟩:=hA z hz q₂ hq₂'
  have zQ28:∀ n,AEMeasurable (fun U:UGroup n=>deriv (characteristic U) z) (μ n):=
    fun n=>(OMA.PR.zQs z).measurable.aemeasurable
  set ν:ℕ->ProbabilityMeasure ℂ:=fun n=>
    ⟨(μ n).map (fun U=>deriv (characteristic U) z),Measure.isProbabilityMeasure_map (zQ28 n)⟩ with hν
  set νl:ProbabilityMeasure ℂ:=
    ⟨gam.map (Xlim z),Measure.isProbabilityMeasure_map (zQ2j z).aemeasurable⟩ with hνl
  have hlim:Tendsto ν atTop (𝓝 νl):=OMA.PR.zQf8 hz μ zQ8
  have zQha:∀ q:ℝ,Measurable fun y:ℂ=> ‖y‖ ^q:=fun q=>by fun_prop
  have hb : ∀ᶠ n in atTop,∀ q∈({q₁,q₂}:Set ℝ),
      Integrable (fun y:ℂ=> ‖y‖ ^q) (ν n:Measure ℂ)∧∫ y, ‖y‖ ^q ∂(ν n:Measure ℂ)<=max C₁ C₂:=by
    filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
    intro q hq
    have hn₁:n>=N₁:=le_trans (le_max_left _ _) hn
    have hn₂:n>=N₂:=le_trans (le_max_right _ _) hn
    have key:∀ C N,n>=N->(∀ n≥N,∀ μ:Measure (Matrix.unitaryGroup (Fin n) ℂ),
        IsProbabilityMeasure μ->μ.IsMulLeftInvariant->
          Integrable (fun U=> ‖deriv (characteristic U) z‖ ^q) μ∧
            ∫ U, ‖deriv (characteristic U) z‖ ^q ∂μ<=C)->C<=max C₁ C₂->
        Integrable (fun y:ℂ=> ‖y‖ ^q) (ν n:Measure ℂ)∧
          ∫ y, ‖y‖ ^q ∂(ν n:Measure ℂ)<=max C₁ C₂:=by
      intro C N hnN hC hCle
      obtain ⟨hi,hle⟩:=hC n hnN (μ n) (zQk8 n) (zQ8 n)
      change Integrable (fun y:ℂ=> ‖y‖ ^q) ((μ n).map _)∧∫ y, ‖y‖ ^q ∂((μ n).map _)<=max C₁ C₂
      refine ⟨(integrable_map_measure (zQha q).aestronglyMeasurable (zQ28 n)).mpr hi,?_⟩
      rw [integral_map (zQ28 n) (zQha q).aestronglyMeasurable]
      exact hle.trans hCle
    rcases hq with rfl | rfl
    · exact key C₁ N₁ hn₁ hC₁ (le_max_left _ _)
    · exact key C₂ N₂ hn₂ hC₂ (le_max_right _ _)
  have hbl:∀ q∈({q₁,q₂}:Set ℝ),Integrable (fun y:ℂ=> ‖y‖ ^q) (νl:Measure ℂ):=by
    intro q hq
    change Integrable (fun y:ℂ=> ‖y‖ ^q) (gam.map (Xlim z))
    rw [integrable_map_measure (zQha q).aestronglyMeasurable (zQ2j z).aemeasurable]
    have hq':-2<q:=by rcases hq with rfl | rfl<;>assumption
    exact zQa0 hz hq'
  obtain ⟨hint,zQnw⟩:=OMA.P_arxiv_2409_03687.zQiq ν νl hlim s q₁ q₂ h₁ h₂ (max C₁ C₂) hb hbl
  have hFm:Measurable (F s):=zQ7h s
  have hdp:∀ n,derivativePower z s=fun U:UGroup n=>F s (deriv (characteristic U) z):=
    fun n=>rfl
  refine ⟨?_,?_⟩
  · filter_upwards [hint] with n hn
    rw [hdp n]
    exact (integrable_map_measure hFm.aestronglyMeasurable (zQ28 n)).mp hn
  · have e1:∀ n,∫ U:UGroup n,derivativePower z s U ∂(μ n)=∫ y,F s y ∂(ν n:Measure ℂ):=by
      intro n
      change _=∫ y,F s y ∂((μ n).map _)
      rw [integral_map (zQ28 n) hFm.aestronglyMeasurable]
      rfl
    have e2:∫ y,F s y ∂(νl:Measure ℂ)=Complex.exp (-(s^2*t))*Complex.Gamma (s+1)/
        Complex.cpow (1-t) (s^2+2*s)*kummerAtOne (s+1) (s^2*t):=by
      change ∫ y,F s y ∂(gam.map (Xlim z))=_
      rw [integral_map (zQ2j z).aemeasurable hFm.aestronglyMeasurable]
      exact zQe0 hz hs
    simp_rw [e1]
    rw [←e2]
    exact zQnw
end OMA.P_arxiv_2409_03687
end
section
open MeasureTheory Set Complex
open scoped Real
namespace OMA.HE
variable {n:ℕ}
noncomputable def Mg (g:ℝ->ℂ) (n:ℕ):Matrix (Fin n) (Fin n) ℂ:=
 Matrix.of fun j k=>∫ t in Ioo (-π) π,
  g t*(Complex.exp (t*Complex.I)^(j:ℕ)*(starRingEnd ℂ) (Complex.exp (t*Complex.I))^(k:ℕ))
lemma zQa2 {g:ℝ->ℂ} (hg:Continuous g) (a b:ℕ):
    Integrable (fun t:ℝ=>g t*(Complex.exp (t*Complex.I)^a*
        (starRingEnd ℂ) (Complex.exp (t*Complex.I))^b))
      (volume.restrict (Ioo (-π) π)):=by
  have he:Continuous (fun t:ℝ=>Complex.exp (t*Complex.I)):=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hc:Continuous (fun t:ℝ=>g t*(Complex.exp (t*Complex.I)^a*
      (starRingEnd ℂ) (Complex.exp (t*Complex.I))^b)):=
    hg.mul ((he.pow a).mul ((Complex.continuous_conj.comp he).pow b))
  exact (hc.integrableOn_Icc (a:=-π) (b:=π)).mono_set Ioo_subset_Icc_self
lemma zQcz (M:Matrix (Fin n) (Fin n) ℂ):
    ∑ σ :Equiv.Perm (Fin n),∑ τ:Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ:ℤ):ℂ)*((Equiv.Perm.sign τ:ℤ):ℂ)*∏ i,M (σ i) (τ i)=
        (n.factorial:ℂ)*M.det:=by
  have zQen:∀ σ:Equiv.Perm (Fin n),∑ τ:Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ:ℤ):ℂ)*((Equiv.Perm.sign τ:ℤ):ℂ)*∏ i,M (σ i) (τ i)=M.det:=by
    intro σ
    have h1:∀ τ:Equiv.Perm (Fin n),∏ i,M (σ i) (τ i)=∏ j,M j ((τ*σ⁻¹) j):=by
      intro τ
      rw [←Equiv.prod_comp σ (fun j=>M j ((τ*σ⁻¹) j))]
      simp
    simp_rw [h1]
    rw [←Fintype.sum_equiv (Equiv.mulRight σ) (fun ρ=>((Equiv.Perm.sign σ:ℤ):ℂ)*
      ((Equiv.Perm.sign (ρ*σ):ℤ):ℂ)*∏ j,M j ((ρ*σ*σ⁻¹) j))
      (fun τ=>((Equiv.Perm.sign σ:ℤ):ℂ)*((Equiv.Perm.sign τ:ℤ):ℂ)*∏ j,M j ((τ*σ⁻¹) j))
      (fun ρ=>rfl)]
    have hs:∀ ρ:Equiv.Perm (Fin n),((Equiv.Perm.sign σ:ℤ):ℂ)*((Equiv.Perm.sign (ρ*σ):ℤ):ℂ)=
        ((Equiv.Perm.sign ρ:ℤ):ℂ):=by
      intro ρ
      rw [Equiv.Perm.sign_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h<;>simp [h]
    simp_rw [hs,mul_inv_cancel_right]
    rw [←Matrix.det_transpose,Matrix.det_apply']
    rfl
  simp_rw [zQen]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
theorem zQa3 {g:ℝ->ℂ} (hg:Continuous g):
    ∫ θ in univ.pi (fun _:Fin n=>Ioo (-π) π),(∏ j,g (θ j))*((OMA.WeylU.Vf θ:ℝ):ℂ)=
      (n.factorial:ℂ)*(Mg g n).det:=by
  have hexp :∀ θ:Fin n->ℝ,(∏ j,g (θ j))*((OMA.WeylU.Vf θ:ℝ):ℂ)=
      ∑ σ : Equiv.Perm (Fin n),∑ τ:Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ:ℤ):ℂ)*((Equiv.Perm.sign τ:ℤ):ℂ)*
          ∏ i,(g (θ i)*(Complex.exp (θ i*Complex.I)^(σ i:ℕ)*
            (starRingEnd ℂ) (Complex.exp (θ i*Complex.I))^(τ i:ℕ))):=by
    intro θ
    rw [OMA.WeylU.zQjw,OMA.WeylU.zQ5z,map_sum,Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _=>?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _=>?_
    simp only [map_mul,map_prod,map_pow,map_intCast,Finset.prod_mul_distrib]
    ring
  have hbox:volume.restrict (univ.pi fun _:Fin n=>Ioo (-π) π)=
      Measure.pi (fun _:Fin n=>volume.restrict (Ioo (-π) π)):=by
    rw [MeasureTheory.volume_pi,Measure.restrict_pi_pi]
  have zQ1w:∀ σ τ:Equiv.Perm (Fin n),
      Integrable (fun θ:Fin n->ℝ=>∏ i,(g (θ i)*(Complex.exp (θ i*Complex.I)^(σ i:ℕ)*
          (starRingEnd ℂ) (Complex.exp (θ i*Complex.I))^(τ i:ℕ))))
        (Measure.pi (fun _:Fin n=>volume.restrict (Ioo (-π) π)))∧
      ∫ θ,∏ i,(g (θ i)*(Complex.exp (θ i*Complex.I)^(σ i:ℕ)*
          (starRingEnd ℂ) (Complex.exp (θ i*Complex.I))^(τ i:ℕ)))
        ∂(Measure.pi (fun _:Fin n=>volume.restrict (Ioo (-π) π)))=
        ∏ i,Mg g n (σ i) (τ i):=by
    intro σ τ
    constructor
    · exact Integrable.fintype_prod (f:=fun i (t:ℝ)=>g t*(Complex.exp (t*Complex.I)^(σ i:ℕ)*
        (starRingEnd ℂ) (Complex.exp (t*Complex.I))^(τ i:ℕ))) fun i=>zQa2 hg _ _
    · rw [integral_fintype_prod_eq_prod (𝕜:=ℂ) (fun i (t:ℝ)=>
        g t*(Complex.exp (t*Complex.I)^(σ i:ℕ)*
          (starRingEnd ℂ) (Complex.exp (t*Complex.I))^(τ i:ℕ)))]
      rfl
  simp_rw [hexp]
  rw [hbox,integral_finset_sum _ (fun σ _=>integrable_finset_sum _
    (fun τ _=>(zQ1w σ τ).1.const_mul _))]
  simp_rw [integral_finset_sum _ (fun τ _=>(zQ1w _ τ).1.const_mul _),integral_const_mul,
    (zQ1w _ _).2]
  exact zQcz (Mg g n)
theorem zQn0 (g:ℝ->ℂ) (hg:Continuous g):
    ((n.factorial:ℂ)*(2*Real.pi)^n)⁻¹*
      ∫ θ in Set.univ.pi (fun _:Fin n=>Set.Ioo (-Real.pi) Real.pi),
        (∏ j,g (θ j))*∏ i:Fin n,∏ j∈Finset.Ioi i,
          ((Complex.normSq (Complex.exp (θ i*Complex.I)-Complex.exp (θ j*Complex.I)):ℝ):ℂ)=
    (Matrix.of fun j k:Fin n=>(2*Real.pi:ℂ)⁻¹*∫ θ in Set.Ioo (-Real.pi) Real.pi,
      g θ*Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)).det:=by
  have hV:∀ θ:Fin n->ℝ,(∏ i:Fin n,∏ j∈Finset.Ioi i,
      ((Complex.normSq (Complex.exp (θ i*Complex.I)-Complex.exp (θ j*Complex.I)):ℝ):ℂ))=
      ((OMA.WeylU.Vf θ:ℝ):ℂ):=by
    intro θ;simp only [OMA.WeylU.Vf,Complex.ofReal_prod]
  simp_rw [hV]
  rw [zQa3 hg]
  have hM:(Matrix.of fun j k:Fin n=>(2*Real.pi:ℂ)⁻¹*∫ θ in Set.Ioo (-Real.pi) Real.pi,
      g θ*Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I))=
      (2*Real.pi:ℂ)⁻¹•Mg g n:=by
    ext j k
    simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Mg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t _=>?_
    congr 1
    rw [←Complex.exp_conj,<-Complex.exp_nat_mul,<-Complex.exp_nat_mul,<-Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast;ring
  rw [hM,Matrix.det_smul,Fintype.card_fin]
  have hf:(n.factorial:ℂ)≠0:=by exact_mod_cast (Nat.factorial_pos n).ne'
  have hp:(2*Real.pi:ℂ)≠0:=by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [inv_pow]
  field_simp
end OMA.HE
end
section
open MeasureTheory Set Complex Matrix
open scoped Real ComplexConjugate ComplexOrder
namespace OMA.TP
variable {n:ℕ}
theorem zQa4 {A:Matrix (Fin n) (Fin n) ℂ} (hA:A.PosSemidef):
 (A.det).re<=Real.exp ((A.trace).re-n):=by
 have hH:=hA.1
 rw [hH.det_eq_prod_eigenvalues,hH.trace_eq_sum_eigenvalues]
 change (∏ i,((hH.eigenvalues i:ℝ):ℂ)).re<=Real.exp ((∑ i,((hH.eigenvalues i:ℝ):ℂ)).re-n)
 have e1:(∏ i,((hH.eigenvalues i:ℝ):ℂ)).re=∏ i,hH.eigenvalues i:=by
  rw [←Complex.ofReal_prod,Complex.ofReal_re]
 have e2:(∑ i,((hH.eigenvalues i:ℝ):ℂ)).re=∑ i,hH.eigenvalues i:=by
  rw [←Complex.ofReal_sum,Complex.ofReal_re]
 rw [e1,e2]
 have h3:Real.exp ((∑ i,hH.eigenvalues i)-n)=∏ i,Real.exp (hH.eigenvalues i-1):=by
  rw [←Real.exp_sum,Finset.sum_sub_distrib]
  simp
 rw [h3]
 refine Finset.prod_le_prod (fun i _=>hA.eigenvalues_nonneg i) fun i _=>?_
 have:=Real.add_one_le_exp (hH.eigenvalues i-1)
 linarith
noncomputable def fc (g:ℝ->ℂ) (m:ℤ):ℂ:=
 (2*π:ℂ)⁻¹*∫ t in Ioo (-π) π,g t*Complex.exp (-((m:ℂ)*t*Complex.I))
lemma zQ6k (g:ℝ->ℂ) (m:ℤ):
 fc g m=fourierCoeffOn (show-π<π by linarith [Real.pi_pos]) g m:=by
 rw [fourierCoeffOn_eq_integral,fc,intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
  integral_Ioc_eq_integral_Ioo,Complex.real_smul]
 have hπ:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 congr 1
 · push_cast;ring
 · refine setIntegral_congr_fun measurableSet_Ioo fun t _=>?_
   rw [fourier_coe_apply,smul_eq_mul,mul_comm (g t)]
   congr 1
   rw [show ((π- -π:ℝ):ℂ)=2*(π:ℂ) by push_cast;ring]
   field_simp
   push_cast
   ring
theorem zQe8 {g:ℝ->ℂ} (hg:Continuous g):
 HasSum (fun m:ℤ=> ‖fc g m‖ ^2) ((2*π)⁻¹*∫ t in Ioo (-π) π, ‖g t‖ ^2):=by
 have hab:-π<π:=by linarith [Real.pi_pos]
 have hL2:MemLp g 2 (volume.restrict (Ioc (-π) π)):=by
  obtain ⟨C,hC⟩:=(isCompact_Icc (a:=-π) (b:=π)).exists_bound_of_continuousOn
   hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun t ht=>hC t (Ioc_subset_Icc_self ht)
 have h:=hasSum_sq_fourierCoeffOn hab hL2
 simp_rw [←zQ6k] at h
 convert h using 1
 rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo,smul_eq_mul]
 congr 1
 ring
theorem zQa5 {g:ℝ->ℂ} (hg:Continuous g) (h1:∀ t, ‖g t‖ =1):
 HasSum (fun m:ℤ=> ‖fc g m‖ ^2) 1:=by
 have h:=zQe8 hg
 simp only [h1,one_pow] at h
 convert h using 1
 rw [setIntegral_const,Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos]),smul_eq_mul,
  mul_one]
 field_simp
 ring
noncomputable def toep (g:ℝ->ℂ) (n:ℕ):Matrix (Fin n) (Fin n) ℂ:=
 Matrix.of fun j k=>fc g (((k:ℕ):ℤ)-((j:ℕ):ℤ))
lemma zQd0 (T:Matrix (Fin n) (Fin n) ℂ):(Tᴴ*T).det=((‖T.det‖ ^2:ℝ):ℂ):=by
 rw [Matrix.det_mul,Matrix.det_conjTranspose,Complex.ofReal_pow,<-Complex.mul_conj',mul_comm]
 rfl
lemma zQb2 (T:Matrix (Fin n) (Fin n) ℂ):
 (Tᴴ*T).trace=∑ k,∑ j,((‖T j k‖ ^2:ℝ):ℂ):=by
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply]
 refine Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun j _=>?_
 rw [Complex.ofReal_pow,<-Complex.mul_conj',mul_comm]
 rfl
theorem zQd1 (T:Matrix (Fin n) (Fin n) ℂ):
 ‖T.det‖ ^2<=Real.exp ((∑ k,∑ j, ‖T j k‖ ^2)-n):=by
 have hpsd:(Tᴴ*T).PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self T
 have h:=zQa4 hpsd
 rw [zQd0,zQb2,Complex.ofReal_re] at h
 have e:(∑ k,∑ j,((‖T j k‖ ^2:ℝ):ℂ)).re=∑ k,∑ j, ‖T j k‖ ^2:=by
  simp only [Complex.re_sum,Complex.ofReal_re]
 rwa [e] at h
lemma zQ2k {a:ℤ->ℝ} (S:Finset ℤ):
 ∑' m,(if m∈S then a m else 0)=∑ m∈S,a m:=by
 rw [tsum_eq_sum (s:=S) (fun m hm=>by simp [hm])]
 exact Finset.sum_congr rfl fun m hm=>by simp [hm]
theorem zQ90 {g:ℝ->ℂ} (hg:Continuous g) (h1:∀ t, ‖g t‖ =1) (M:ℕ) (hM0:0<M)
    (hM:∑ m∈Finset.Ioo (-(M:ℤ)) M, ‖fc g m‖ ^2<=1/2):
    ‖(toep g n).det‖ ^2<=Real.exp (-((min M n:ℕ):ℝ)/4):=by
  refine (zQd1 (toep g n)).trans (Real.exp_le_exp.mpr ?_)
  set a:ℤ->ℝ:=fun m=> ‖fc g m‖ ^2 with ha
  have hs:HasSum a 1:=zQa5 hg h1
  have hsum:Summable a:=hs.summable
  have ha0:∀ m,0<=a m:=fun m=>by positivity
  set L:ℕ:=min M n with hL
  have hLM:L<=M:=min_le_left _ _
  have hLn:L<=n:=min_le_right _ _
  set W:Fin n->Finset ℤ:=fun k=>(Finset.univ:Finset (Fin n)).image fun j:Fin n=>((k:ℕ):ℤ)-((j:ℕ):ℤ) with hW
  have hSk:∀ k:Fin n,∑ j:Fin n, ‖toep g n j k‖ ^2=∑ m∈W k,a m:=by
    intro k
    rw [hW,Finset.sum_image]
    · rfl
    · intro i _ j _ h
      exact Fin.ext (by have:=h;simp only at this;omega)
  have zQk9:∀ k:Fin n,∀ m∈W k,(k:ℤ)-n< m∧m<=k:=by
    intro k m hm
    rw [hW,Finset.mem_image] at hm
    obtain ⟨j,-,rfl⟩:=hm
    have:=j.isLt
    constructor<;>omega
  set Pp:ℝ:=∑' m,(if (M:ℤ)<=m then a m else 0) with hPp
  set Pm:ℝ:=∑' m,(if m<=-(M:ℤ) then a m else 0) with hPm
  have hsp:Summable fun m=>(if (M:ℤ)<=m then a m else 0):=
    Summable.of_nonneg_of_le (fun m=>by split_ifs<;>simp [ha0]) (fun m=>by
      split_ifs<;>simp [ha0]) hsum
  have hsm:Summable fun m=>(if m<=-(M:ℤ) then a m else 0):=
    Summable.of_nonneg_of_le (fun m=>by split_ifs<;>simp [ha0]) (fun m=>by
      split_ifs<;>simp [ha0]) hsum
  have hsf:∀ S:Finset ℤ,Summable fun m=>(if m∈S then a m else 0):=fun S=>
    Summable.of_nonneg_of_le (fun m=>by split_ifs<;>simp [ha0]) (fun m=>by
      split_ifs<;>simp [ha0]) hsum
  have hdec:Pp+Pm+∑ m∈Finset.Ioo (-(M:ℤ)) M,a m=1:=by
    rw [←zQ2k,hPp,hPm,<-Summable.tsum_add hsp hsm,
       <-Summable.tsum_add (hsp.add hsm) (hsf _),<-hs.tsum_eq]
    congr 1
    funext m
    simp only [Finset.mem_Ioo]
    by_cases h1:(M:ℤ)<=m
    · have h2:¬m<=-(M:ℤ):=by omega
      have h3:¬(-(M:ℤ)< m∧m<M):=by omega
      simp [h1,h2,h3]
    · by_cases h2:m<=-(M:ℤ)
      · have h3:¬(-(M:ℤ)< m∧m<M):=by omega
        simp [h1,h2,h3]
      · have h3:(-(M:ℤ)< m∧m<M):=by omega
        simp [h1,h2,h3]
  have hPP:1/2<=Pp+Pm:=by
    have:=hM;linarith [hdec]
  have zQnx:∀ k:Fin n,(k:ℕ)<L->∑ m∈W k,a m+Pp<=1:=by
    intro k hk
    rw [←zQ2k,hPp,<-Summable.tsum_add (hsf _) hsp,<-hs.tsum_eq]
    refine Summable.tsum_le_tsum (fun m=>?_) ((hsf _).add hsp) hsum
    by_cases hmW:m∈W k
    · have:=(zQk9 k m hmW).2
      have h':¬(M:ℤ)<=m:=by omega
      simp [hmW,h']
    · by_cases h':(M:ℤ)<=m<;>simp [hmW,h',ha0]
  have zQml:∀ k:Fin n,n-L<=(k:ℕ)->∑ m∈W k,a m+Pm<=1:=by
    intro k hk
    rw [←zQ2k,hPm,<-Summable.tsum_add (hsf _) hsm,<-hs.tsum_eq]
    refine Summable.tsum_le_tsum (fun m=>?_) ((hsf _).add hsm) hsum
    by_cases hmW:m∈W k
    · have:=(zQk9 k m hmW).1
      have h':¬m<=-(M:ℤ):=by omega
      simp [hmW,h']
    · by_cases h':m<=-(M:ℤ)<;>simp [hmW,h',ha0]
  have hle1:∀ k:Fin n,∑ m∈W k,a m<=1:=by
    intro k
    rw [←zQ2k,<-hs.tsum_eq]
    exact Summable.tsum_le_tsum (fun m=>by split_ifs<;>simp [ha0]) (hsf _) hsum
  set D:Fin n->ℝ:=fun k=>1-∑ m∈W k,a m with hD
  have hD0:∀ k,0<=D k:=fun k=>by simp only [hD];linarith [hle1 k]
  have htot:(n:ℝ)-∑ k:Fin n,∑ m∈W k,a m=∑ k,D k:=by
    simp only [hD,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
  let eL:Fin L↪Fin n:=⟨fun i=>⟨i,lt_of_lt_of_le i.isLt hLn⟩,fun i j h=>by
    simpa [Fin.ext_iff] using h⟩
  let eR:Fin L↪Fin n:=⟨fun i=>⟨n-L+i,by omega⟩,fun i j h=>by
    simp only [Fin.mk.injEq] at h;exact Fin.ext (by omega)⟩
  have zQny:∑ i:Fin L,D (eL i)<=∑ k,D k:=by
    rw [←Finset.sum_map Finset.univ eL]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _=>hD0 k
  have zQnz:∑ i:Fin L,D (eR i)<=∑ k,D k:=by
    rw [←Finset.sum_map Finset.univ eR]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _=>hD0 k
  have hLp:(L:ℝ)*Pp<=∑ k,D k:=by
    refine le_trans ?_ zQny
    rw [show (L:ℝ)*Pp=∑ _i:Fin L,Pp by simp]
    refine Finset.sum_le_sum fun i _=>?_
    have:=zQnx (eL i) i.isLt
    simp only [hD];linarith
  have hLm:(L:ℝ)*Pm<=∑ k,D k:=by
    refine le_trans ?_ zQnz
    rw [show (L:ℝ)*Pm=∑ _i:Fin L,Pm by simp]
    refine Finset.sum_le_sum fun i _=>?_
    have:=zQml (eR i) (Nat.le_add_right _ _)
    simp only [hD];linarith
  have zQq5:(0:ℝ)<=L:=by positivity
  have key:(L:ℝ)/4<=∑ k,D k:=by nlinarith
  simp_rw [hSk]
  linarith [htot]
end OMA.TP
end
section
open MeasureTheory Set Complex
open scoped Real ENNReal InnerProductSpace RealInnerProductSpace
namespace OMA.NM
lemma zQ55 {c:ℝ} (hc:0<c):
 Integrable (fun ξ:ℂ=>Real.exp (-c* ‖ξ‖ ^2)):=by
 by_contra h
 have h1:=GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=ℂ) hc
 rw [integral_undef h] at h1
 exact (ne_of_lt (by positivity)) h1
lemma zQbs (ν:Measure ℂ) [IsProbabilityMeasure ν] {a:ℝ} (ha:0<a):
    ∫ ξ:ℂ,((Real.exp (-(1/(4*a))* ‖ξ‖ ^2):ℝ):ℂ)*charFun ν ξ=
      (4*π*a:ℂ)*∫ y,((Real.exp (-a* ‖y‖ ^2):ℝ):ℂ) ∂ν:=by
  set b:ℝ:=1/(4*a) with hb
  have hb0:0<b:=one_div_pos.mpr (by linarith)
  let f:ℂ->ℂ->ℂ:=fun ξ y=>
    ((Real.exp (-b* ‖ξ‖ ^2):ℝ):ℂ)*Complex.exp ((⟪y,ξ⟫_ℝ:ℂ)*Complex.I)
  have zQ5q:Continuous fun p:ℂ× ℂ=>f p.1 p.2:=by
    refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.norm.pow 2)))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_snd.inner continuous_fst)).mul continuous_const))
  have hf:Integrable (Function.uncurry f) ((volume:Measure ℂ).prod ν):=by
    refine Integrable.mono' ((zQ55 hb0).mul_prod (integrable_const (1:ℝ)))
      zQ5q.aestronglyMeasurable (Filter.Eventually.of_forall fun p=>?_)
    show ‖f p.1 p.2‖ <=Real.exp (-b* ‖p.1‖ ^2)*1
    simp only [f,norm_mul,Complex.norm_real,Complex.norm_exp_ofReal_mul_I,mul_one,
      Real.norm_eq_abs,Real.abs_exp,le_refl]
  calc ∫ ξ:ℂ,((Real.exp (-b* ‖ξ‖ ^2):ℝ):ℂ)*charFun ν ξ
      = ∫ ξ:ℂ,∫ y,f ξ y ∂ν:=by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ=>?_)
        simp only [f]
        rw [charFun_apply,<-integral_const_mul]
    _=∫ y,(∫ ξ:ℂ,f ξ y) ∂ν:=integral_integral_swap hf
    _ = ∫ y,(4*π*a:ℂ)*((Real.exp (-a* ‖y‖ ^2):ℝ):ℂ) ∂ν:=by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y=>?_)
        have h:=GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V:=ℂ) (b:=(b:ℂ))
          (by simpa using hb0) Complex.I y
        have e:∀ ξ:ℂ,f ξ y=
            Complex.exp (-(b:ℂ)*(‖ξ‖ :ℂ)^2+Complex.I*(⟪y,ξ⟫_ℝ:ℂ)):=by
          intro ξ
          simp only [f]
          rw [Complex.ofReal_exp,<-Complex.exp_add]
          congr 1
          push_cast
          ring
        simp_rw [e]
        rw [h,Complex.finrank_real_complex,show ((2:ℕ):ℂ)/2=1 by norm_num,
          Complex.cpow_one,Complex.ofReal_exp]
        have hb':(b:ℂ)=1/(4*a):=by rw [hb];push_cast;ring
        have ha':(a:ℂ)≠0:=by exact_mod_cast ha.ne'
        rw [hb',Complex.I_sq]
        have k1:(4:ℂ)*(1/(4*a))=(a:ℂ)⁻¹:=by
          rw [one_div,mul_inv,<-mul_assoc,mul_inv_cancel₀ (by norm_num:(4:ℂ)≠0),one_mul]
        rw [k1,one_div,div_inv_eq_mul,div_inv_eq_mul]
        congr 1
        · ring
        · congr 1
          push_cast
          ring
    _=(4*π*a:ℂ)*∫ y,((Real.exp (-a* ‖y‖ ^2):ℝ):ℂ) ∂ν:=integral_const_mul _ _
lemma zQf9 (ν:Measure ℂ) [IsProbabilityMeasure ν] {a:ℝ} (ha:0<a):
    ∫ y,Real.exp (-a* ‖y‖ ^2) ∂ν<=
      (4*π*a)⁻¹*∫ ξ:ℂ,Real.exp (-(1/(4*a))* ‖ξ‖ ^2)* ‖charFun ν ξ‖ :=by
  have h:=zQbs ν ha
  have hpos:0<4*π*a:=by have:=Real.pi_pos;positivity
  rw [le_inv_mul_iff₀ hpos]
  have h2: ‖∫ ξ:ℂ,((Real.exp (-(1/(4*a))* ‖ξ‖ ^2):ℝ):ℂ)*charFun ν ξ‖ <=
      ∫ ξ:ℂ,Real.exp (-(1/(4*a))* ‖ξ‖ ^2)* ‖charFun ν ξ‖ :=by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    funext ξ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have e: ‖(4*π*a:ℂ)*∫ y,((Real.exp (-a* ‖y‖ ^2):ℝ):ℂ) ∂ν‖ =
      4*π*a*∫ y,Real.exp (-a* ‖y‖ ^2) ∂ν:=by
    rw [integral_complex_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun y=>(Real.exp_pos _).le)]
    congr 1
    rw [show (4*π*a:ℂ)=((4*π*a:ℝ):ℂ) by push_cast;ring,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hpos]
  rw [h,e] at h2
  exact h2
lemma zQe9 (ν:Measure ℂ) [IsProbabilityMeasure ν] {a:ℝ} (ha:0<a):
    ∫⁻ y,ENNReal.ofReal (Real.exp (-a* ‖y‖ ^2)) ∂ν<=ENNReal.ofReal (4*π*a)⁻¹*
      ∫⁻ ξ:ℂ,ENNReal.ofReal (Real.exp (-(1/(4*a))* ‖ξ‖ ^2))* ‖charFun ν ξ‖ₑ:=by
  have hb:0<1/(4*a):=one_div_pos.mpr (by linarith)
  have hi1:Integrable (fun y:ℂ=>Real.exp (-a* ‖y‖ ^2)) ν:=by
    refine (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun y=>?_)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    have:=sq_nonneg ‖y‖
    nlinarith
  have hi2:Integrable (fun ξ:ℂ=>Real.exp (-(1/(4*a))* ‖ξ‖ ^2)* ‖charFun ν ξ‖):=by
    refine (zQ55 hb).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun ξ=>?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_charFun_le_one ξ)
  rw [←ofReal_integral_eq_lintegral_ofReal hi1
    (Filter.Eventually.of_forall fun y=>(Real.exp_pos _).le)]
  have e2:∫⁻ ξ:ℂ,ENNReal.ofReal (Real.exp (-(1/(4*a))* ‖ξ‖ ^2))* ‖charFun ν ξ‖ₑ=
      ENNReal.ofReal (∫ ξ:ℂ,Real.exp (-(1/(4*a))* ‖ξ‖ ^2)* ‖charFun ν ξ‖):=by
    rw [ofReal_integral_eq_lintegral_ofReal hi2
      (Filter.Eventually.of_forall fun ξ=>mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    congr 1
    funext ξ
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,ofReal_norm]
  have hpos:0<4*π*a:=by have:=Real.pi_pos;positivity
  rw [e2,<-ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  exact ENNReal.ofReal_le_ofReal (zQf9 ν ha)
lemma zQfa {β x:ℝ} (hβ0:0<β) (hβ1:β<1) (hx:0<x):
    ∫⁻ a in Ioi (0:ℝ),ENNReal.ofReal (a^(β-1)*(4*π*a)⁻¹*
      Real.exp (-(1/(4*a))*x))=
      ENNReal.ofReal ((4*π)⁻¹*((1/(x/4))^(1-β)*Real.Gamma (1-β))):=by
  set g:ℝ->ℝ:=fun t=>(4*π)⁻¹*(t^(-β)*Real.exp (-((x/4)*t))) with hg
  have hR:∫ t in Ioi (0:ℝ),g t=(4*π)⁻¹*((1/(x/4))^(1-β)*Real.Gamma (1-β)):=by
    simp only [hg]
    rw [integral_const_mul]
    congr 1
    have:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=1-β) (r:=x/4) (by linarith)
      (by positivity)
    rw [show (1-β)-1=-β by ring] at this
    exact this
  have hΓ:=Real.Gamma_pos_of_pos (show 0<1-β by linarith)
  have hpos:0<(4*π)⁻¹*((1/(x/4))^(1-β)*Real.Gamma (1-β)):=
    mul_pos (inv_pos.mpr (by positivity))
      (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr (by linarith)) _) hΓ)
  have hcv:=integral_comp_rpow_Ioi g (p:=-1) (by norm_num)
  have zQo0:∀ a∈Ioi (0:ℝ),(|(-1:ℝ)| *a^((-1:ℝ)-1))•g (a^(-1:ℝ))=
      a^(β-1)*(4*π*a)⁻¹*Real.exp (-(1/(4*a))*x):=by
    intro a ha
    have ha:(0:ℝ)<a:=ha
    simp only [hg,smul_eq_mul]
    rw [Real.rpow_neg_one,abs_neg,abs_one,one_mul,Real.inv_rpow ha.le,Real.rpow_neg ha.le β,
      inv_inv,show (-1:ℝ)-1=-2 by norm_num,Real.rpow_neg ha.le 2,Real.rpow_sub ha,
      Real.rpow_one,show a^(2:ℝ)=a^2 by norm_cast]
    have he:-((x/4)*a⁻¹)=-(1/(4*a))*x:=by ring
    rw [he]
    ring
  have hL:∫ a in Ioi (0:ℝ),a^(β-1)*(4*π*a)⁻¹*Real.exp (-(1/(4*a))*x)=
      (4*π)⁻¹*((1/(x/4))^(1-β)*Real.Gamma (1-β)):=by
    rw [←hR,<-hcv]
    exact (setIntegral_congr_fun measurableSet_Ioi zQo0).symm
  have hint:IntegrableOn (fun a:ℝ=>a^(β-1)*(4*π*a)⁻¹*
      Real.exp (-(1/(4*a))*x)) (Ioi 0):=by
    by_contra h
    rw [integral_undef h] at hL
    linarith
  have hnn:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun a:ℝ=>a^(β-1)*(4*π*a)⁻¹*
      Real.exp (-(1/(4*a))*x):=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun a (ha:0<a)=>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _)
        (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) ha.le)))
        (Real.exp_pos _).le)
  rw [←hL]
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
theorem zQd2 (b : ℝ) (hb0:0<b) (hb2:b<2):∃ C:ℝ,∀ ν:Measure ℂ,
    IsProbabilityMeasure ν->∫⁻ y,ENNReal.ofReal (‖y‖ ^(-b)) ∂ν<=
      ENNReal.ofReal C*(1+∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (‖ξ‖ ^(b-2))):=by
  set β:=b/2 with hβ
  have hβ0:0<β:=by rw [hβ];linarith
  have hβ1:β<1:=by rw [hβ];linarith
  set C1:ℝ:=∫ a in Ioc (0:ℝ) 1,a^(β-1) with hC1
  set C2:ℝ:=(4*π)⁻¹*(4^(1-β)*Real.Gamma (1-β)) with hC2
  have hΓ:=Real.Gamma_pos_of_pos hβ0
  have hΓ':=Real.Gamma_pos_of_pos (show 0<1-β by linarith)
  have zQq6:0<=C1:=setIntegral_nonneg measurableSet_Ioc fun a ha=>Real.rpow_nonneg ha.1.le _
  have zQo1:0<=C2:=mul_nonneg (inv_nonneg.mpr (by positivity))
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hΓ'.le)
  refine ⟨(Real.Gamma β)⁻¹*(C1+C2),fun ν hν=>?_⟩
  haveI:=hν
  have hrep:∀ y:ℂ,ENNReal.ofReal (‖y‖ ^(-b))<=ENNReal.ofReal (Real.Gamma β)⁻¹*
      ∫⁻ a in Ioi (0:ℝ),ENNReal.ofReal (a^(β-1)*Real.exp (-(‖y‖ ^2*a))):=by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · rw [norm_zero,Real.zero_rpow (by linarith),ENNReal.ofReal_zero]
      exact zero_le
    · have hr:0< ‖y‖ ^2:=pow_pos (norm_pos_iff.mpr hy) 2
      have hI:=Real.integral_rpow_mul_exp_neg_mul_Ioi hβ0 hr
      have hint:IntegrableOn (fun t:ℝ=>t^(β-1)*Real.exp (-(‖y‖ ^2*t))) (Ioi 0):=by
        by_contra h
        rw [integral_undef h] at hI
        have:0<(1/ ‖y‖ ^2)^β*Real.Gamma β:=
          mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hr) _) hΓ
        linarith
      have hnn:0≤ᵐ[volume.restrict (Ioi (0:ℝ))]
          fun t:ℝ=>t^(β-1)*Real.exp (-(‖y‖ ^2*t)):=
        (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t (ht:0<t)=>
          mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
      have hlin:∫⁻ a in Ioi (0:ℝ),ENNReal.ofReal (a^(β-1)*Real.exp (-(‖y‖ ^2*a)))=
          ENNReal.ofReal ((1/ ‖y‖ ^2)^β*Real.Gamma β):=by
        rw [←hI]
        exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
      rw [hlin,<-ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le)]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      rw [mul_comm ((1/ ‖y‖ ^2)^β) _,<-mul_assoc,inv_mul_cancel₀ hΓ.ne',one_mul,one_div,
        Real.inv_rpow (by positivity),<-Real.rpow_natCast,<-Real.rpow_mul (norm_nonneg _),
         <-Real.rpow_neg (norm_nonneg _)]
      congr 1
      rw [hβ]
      push_cast
      ring
  have zQmm:Measurable (Function.uncurry fun (y:ℂ) (a:ℝ)=>
      ENNReal.ofReal (a^(β-1)*Real.exp (-(‖y‖ ^2*a)))):=by
    show Measurable fun p:ℂ×ℝ=>ENNReal.ofReal (p.2^(β-1)*Real.exp (-(‖p.1‖ ^2*p.2)))
    exact Measurable.ennreal_ofReal (by fun_prop)
  have zQmn:Measurable (Function.uncurry fun (a:ℝ) (ξ:ℂ)=> ‖charFun ν ξ‖ₑ*
      ENNReal.ofReal (a^(β-1)*(4*π*a)⁻¹*Real.exp (-(1/(4*a))* ‖ξ‖ ^2))):=by
    show Measurable fun p:ℝ× ℂ=> ‖charFun ν p.2‖ₑ*
      ENNReal.ofReal (p.1^(β-1)*(4*π*p.1)⁻¹*Real.exp (-(1/(4*p.1))* ‖p.2‖ ^2))
    exact ((measurable_charFun.comp measurable_snd).enorm).mul
      (Measurable.ennreal_ofReal (by fun_prop))
  have hne0:∀ᵐ ξ:ℂ,ξ≠0:=by
    rw [ae_iff]
    simp only [ne_eq,not_not,Set.setOf_eq_eq_singleton,measure_singleton]
  have hK:∀ ξ:ℂ,ξ≠0->∫⁻ a in Ioi (1:ℝ),ENNReal.ofReal (a^(β-1)*(4*π*a)⁻¹*
      Real.exp (-(1/(4*a))* ‖ξ‖ ^2))<=ENNReal.ofReal C2*ENNReal.ofReal (‖ξ‖ ^(b-2)):=by
    intro ξ hξ
    have hx:0< ‖ξ‖ ^2:=pow_pos (norm_pos_iff.mpr hξ) 2
    refine (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)).trans ?_
    rw [zQfa hβ0 hβ1 hx,<-ENNReal.ofReal_mul zQo1]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have e:(1/(‖ξ‖ ^2/4))^(1-β)=4^(1-β)* ‖ξ‖ ^(b-2):=by
      rw [one_div,inv_div,div_eq_mul_inv,Real.mul_rpow (by norm_num) (by positivity),
        Real.inv_rpow (by positivity),<-Real.rpow_natCast,<-Real.rpow_mul (norm_nonneg _),
         <-Real.rpow_neg (norm_nonneg _)]
      congr 2
      rw [hβ]
      push_cast
      ring
    rw [e,hC2]
    ring
  have zQo2 :∫⁻ a in Ioc (0:ℝ) 1,∫⁻ y,ENNReal.ofReal (a^(β-1)*
      Real.exp (-(‖y‖ ^2*a))) ∂ν<=ENNReal.ofReal C1:=by
    have hint:IntegrableOn (fun a:ℝ=>a^(β-1)) (Ioc 0 1):=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    rw [hC1,ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun a ha=>Real.rpow_nonneg ha.1.le _))]
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun a ha=>?_))
    calc ∫⁻ y,ENNReal.ofReal (a^(β-1)*Real.exp (-(‖y‖ ^2*a))) ∂ν
        ≤ ∫⁻ _y,ENNReal.ofReal (a^(β-1)) ∂ν:=by
          refine lintegral_mono fun y=>ENNReal.ofReal_le_ofReal ?_
          have h1:Real.exp (-(‖y‖ ^2*a))<=1:=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) ha.1.le))
          exact mul_le_of_le_one_right (Real.rpow_nonneg ha.1.le _) h1
      _=ENNReal.ofReal (a^(β-1)):=by rw [lintegral_const,measure_univ,mul_one]
  have zQmo : ∫⁻ a in Ioi (1:ℝ),∫⁻ y,ENNReal.ofReal (a^(β-1)*
      Real.exp (-(‖y‖ ^2*a))) ∂ν<=
      ENNReal.ofReal C2*∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (‖ξ‖ ^(b-2)):=by
    calc ∫⁻ a in Ioi (1:ℝ),∫⁻ y,ENNReal.ofReal (a^(β-1)*Real.exp (-(‖y‖ ^2*a))) ∂ν
        ≤ ∫⁻ a in Ioi (1:ℝ),∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (a^(β-1)*
            (4*π*a)⁻¹*Real.exp (-(1/(4*a))* ‖ξ‖ ^2)):=by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
            (Filter.Eventually.of_forall fun a ha=>?_))
          have ha0:(0:ℝ)<a:=lt_trans one_pos ha
          have hq:0<=(4*π*a)⁻¹:=
            inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) ha0.le)
          calc ∫⁻ y,ENNReal.ofReal (a^(β-1)*Real.exp (-(‖y‖ ^2*a))) ∂ν
              = ENNReal.ofReal (a^(β-1))*
                  ∫⁻ y,ENNReal.ofReal (Real.exp (-a* ‖y‖ ^2)) ∂ν:=by
                rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                funext y
                rw [←ENNReal.ofReal_mul (Real.rpow_nonneg ha0.le _),neg_mul,mul_comm a]
            _ ≤ ENNReal.ofReal (a^(β-1))*(ENNReal.ofReal (4*π*a)⁻¹*
                  ∫⁻ ξ:ℂ,ENNReal.ofReal (Real.exp (-(1/(4*a))* ‖ξ‖ ^2))*
                    ‖charFun ν ξ‖ₑ):=by
                exact mul_le_mul_right (zQe9 ν ha0) _
            _ = ∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (a^(β-1)*
                  (4*π*a)⁻¹*Real.exp (-(1/(4*a))* ‖ξ‖ ^2)):=by
                rw [←mul_assoc,<-lintegral_const_mul' _ _
                  (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
                congr 1
                funext ξ
                rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ha0.le _) hq),
                  ENNReal.ofReal_mul (Real.rpow_nonneg ha0.le _)]
                ring
      _ = ∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*∫⁻ a in Ioi (1:ℝ),ENNReal.ofReal (a^(β-1)*
            (4*π*a)⁻¹*Real.exp (-(1/(4*a))* ‖ξ‖ ^2)):=by
          rw [lintegral_lintegral_swap zQmn.aemeasurable]
          congr 1
          funext ξ
          rw [lintegral_const_mul' _ _ enorm_ne_top]
      _ ≤ ∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*(ENNReal.ofReal C2*ENNReal.ofReal (‖ξ‖ ^(b-2))):=by
          refine lintegral_mono_ae ?_
          filter_upwards [hne0] with ξ hξ
          exact mul_le_mul_right (hK ξ hξ) _
      _ = ENNReal.ofReal C2*∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (‖ξ‖ ^(b-2)):=by
          rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          funext ξ
          ring
  have zQ2c:∫⁻ a in Ioi (0:ℝ),∫⁻ y,ENNReal.ofReal (a^(β-1)*
      Real.exp (-(‖y‖ ^2*a))) ∂ν<=ENNReal.ofReal C1+
        ENNReal.ofReal C2*∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (‖ξ‖ ^(b-2)):=by
    rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact (lintegral_union_le _ _ _).trans (add_le_add zQo2 zQmo)
  calc ∫⁻ y,ENNReal.ofReal (‖y‖ ^(-b)) ∂ν
      ≤ ∫⁻ y,ENNReal.ofReal (Real.Gamma β)⁻¹*
          (∫⁻ a in Ioi (0:ℝ),ENNReal.ofReal (a^(β-1)*Real.exp (-(‖y‖ ^2*a)))) ∂ν:=
        lintegral_mono hrep
    _ = ENNReal.ofReal (Real.Gamma β)⁻¹*∫⁻ a in Ioi (0:ℝ),∫⁻ y,
          ENNReal.ofReal (a^(β-1)*Real.exp (-(‖y‖ ^2*a))) ∂ν:=by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap zQmm.aemeasurable]
    _ ≤ ENNReal.ofReal (Real.Gamma β)⁻¹*(ENNReal.ofReal C1+
          ENNReal.ofReal C2*∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (‖ξ‖ ^(b-2))):=
        mul_le_mul_right zQ2c _
    _ ≤ ENNReal.ofReal ((Real.Gamma β)⁻¹*(C1+C2))*
          (1+∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (‖ξ‖ ^(b-2))):=by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le),mul_assoc]
        refine mul_le_mul_right ?_ _
        rw [mul_add,mul_one]
        exact add_le_add (ENNReal.ofReal_le_ofReal (by linarith))
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _)
end OMA.NM
end
section
open scoped BigOperators ComplexConjugate ComplexOrder
open Matrix Finset
namespace OMA.WDCToep
def cc (c:ℕ->ℂ) (l j:ℕ):ℂ:=if j<=l then c (l-j) else 0
lemma zQfb (z:ℂ):(z*star z).re= ‖z‖ ^2:=by
 rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
theorem zQ65 {n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (hA:A.PosSemidef):
    ‖A.det‖ <=Real.exp (A.trace.re-n):=by
  classical
  rw [hA.1.det_eq_prod_eigenvalues,hA.1.trace_eq_sum_eigenvalues]
  have h0:∀ i,0<=hA.1.eigenvalues i:=hA.eigenvalues_nonneg
  calc ‖∏ i,((hA.1.eigenvalues i:ℝ):ℂ)‖ =∏ i,hA.1.eigenvalues i:=by
        rw [norm_prod]
        refine Finset.prod_congr rfl fun i _=>?_
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h0 i)]
    _ ≤ ∏ i,Real.exp (hA.1.eigenvalues i-1):=by
        refine Finset.prod_le_prod (fun i _=>h0 i) fun i _=>?_
        have:=Real.add_one_le_exp (hA.1.eigenvalues i-1)
        linarith
    _=Real.exp (∑ i,(hA.1.eigenvalues i-1)):=(Real.exp_sum _ _).symm
    _ = _:=by
        congr 1
        rw [Complex.re_sum,Finset.sum_sub_distrib]
        simp
theorem zQj1 {n :ℕ} (a:Fin n->Fin n->ℂ) (D:ℝ) (hD:0<=D)
    (hrow:∀ j,∑ i, ‖a j i‖ <=D) (hcol:∀ i,∑ j, ‖a j i‖ <=D) (x:Fin n->ℂ):
    ∑ j, ‖∑ i,a j i*x i‖ ^2<=D^2*∑ i, ‖x i‖ ^2:=by
  calc ∑ j, ‖∑ i,a j i*x i‖ ^2
         <=∑ j,(∑ i, ‖a j i‖)*(∑ i, ‖a j i‖ * ‖x i‖ ^2):=by
        refine Finset.sum_le_sum fun j _=>?_
        calc ‖∑ i,a j i*x i‖ ^2<=(∑ i, ‖a j i‖ * ‖x i‖)^2:=by
              gcongr
              refine (norm_sum_le _ _).trans (le_of_eq ?_)
              simp [norm_mul]
          _ ≤ _ :=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _=>norm_nonneg _)
                (fun i _=>by positivity) (fun i _=>le_of_eq (by ring))
    _ ≤ ∑ j,D*(∑ i, ‖a j i‖ * ‖x i‖ ^2):=by
        refine Finset.sum_le_sum fun j _=>?_
        exact mul_le_mul_of_nonneg_right (hrow j) (by positivity)
    _ = D*∑ i, ‖x i‖ ^2*(∑ j, ‖a j i‖):=by
        rw [←Finset.mul_sum,Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _=>?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _=>?_
        ring
    _ ≤ D*∑ i, ‖x i‖ ^2*D:=by
        gcongr with i
        exact hcol i
    _ = D^2*∑ i, ‖x i‖ ^2:=by
        rw [←Finset.sum_mul]
        ring
theorem zQgr (c d:ℕ->ℂ)
    (hcd:∀ m:ℕ,∑ i∈Finset.range (m+1),c i*d (m-i)=if m=0 then 1 else 0)
    (j k N:ℕ) (hk:k<N):
    ∑ l∈Finset.range N,cc c l j*cc d k l=if j=k then 1 else 0:=by
  by_cases hjk:j<=k
  · have hN:N=j+(N-j):=by omega
    rw [hN,Finset.sum_range_add]
    have h1:∑ l∈Finset.range j,cc c l j*cc d k l=0:=by
      refine Finset.sum_eq_zero fun l hl=>?_
      have:¬j<=l:=by have:=Finset.mem_range.1 hl;omega
      simp [cc,this]
    have zQr:Finset.range (k-j+1)⊆Finset.range (N-j):=by
      intro i hi;simp only [Finset.mem_range] at hi ⊢;omega
    have h2:∑ i∈Finset.range (N-j),cc c (j+i) j*cc d k (j+i)
        =∑ i∈Finset.range (k-j+1),c i*d (k-j-i):=by
      rw [←Finset.sum_subset zQr]
      · refine Finset.sum_congr rfl fun i hi=>?_
        have hi':=Finset.mem_range.1 hi
        have e1:j<=j+i:=by omega
        have e2:j+i<=k:=by omega
        simp only [cc,e1,e2,if_true]
        congr 2<;>omega
      · intro i _ hi
        have:¬j+i<=k:=by simp only [Finset.mem_range] at hi;omega
        simp [cc,this]
    rw [h1,zero_add,h2,hcd (k-j)]
    by_cases h:j=k
    · subst h;simp
    · have:k-j≠0:=by omega
      simp [h,this]
  · have hne:j≠k:=by omega
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun l _=>?_
    by_cases h1:j<=l
    · have:¬l<=k:=by omega
      simp [cc,this]
    · simp [cc,h1]
theorem zQlc (d:ℕ->ℂ) (n j:ℕ) (hj:j<=n):
 ∑ i∈Finset.range n, ‖cc d i j‖ <=∑ m∈Finset.range n, ‖d m‖ :=by
 have hN:n=j+(n-j):=by omega
 conv_lhs=>rw [hN,Finset.sum_range_add]
 have h1:∑ i∈Finset.range j, ‖cc d i j‖ =0:=by
  refine Finset.sum_eq_zero fun l hl=>?_
  have:¬j<=l:=by have:=Finset.mem_range.1 hl;omega
  simp [cc,this]
 have h2:∑ i∈Finset.range (n-j), ‖cc d (j+i) j‖ =∑ i∈Finset.range (n-j), ‖d i‖ :=by
  refine Finset.sum_congr rfl fun i _=>?_
  simp [cc]
 rw [h1,zero_add,h2]
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
  (fun _ _ _=>norm_nonneg _)
theorem zQld (d:ℕ->ℂ) (n i:ℕ) (hi:i<n):
 ∑ j∈Finset.range n, ‖cc d i j‖ <=∑ m∈Finset.range n, ‖d m‖ :=by
 have zQr:Finset.range (i+1)⊆Finset.range n:=Finset.range_subset_range.2 (by omega)
 rw [←Finset.sum_subset zQr]
 · have:∑ j∈Finset.range (i+1), ‖cc d i j‖ =∑ j∈Finset.range (i+1), ‖d j‖ :=by
    rw [←Finset.sum_range_reflect (fun m=> ‖d m‖) (i+1)]
    refine Finset.sum_congr rfl fun j hj=>?_
    have hj':=Finset.mem_range.1 hj
    have e:j<=i:=by omega
    simp only [cc,e,if_true]
    congr 2
   rw [this]
   exact Finset.sum_le_sum_of_subset_of_nonneg zQr (fun _ _ _=>norm_nonneg _)
 · intro j _ hj
   have:¬j<=i:=by simp only [Finset.mem_range] at hj;omega
   simp [cc,this]
theorem zQkm (f:ℕ->ℝ) (hf:∀ m,0<=f m) (n L:ℕ):
    ∑ s∈Finset.range n,∑ l∈Finset.range L,f (s+1+l)
       <=∑ m∈Finset.range (n+L),(m:ℝ)*f m:=by
  calc ∑ s∈Finset.range n,∑ l∈Finset.range L,f (s+1+l)
         <=∑ s∈Finset.range n,∑ m∈Finset.range (n+L),if s+1<=m then f m else 0:=by
        refine Finset.sum_le_sum fun s hs=>?_
        have hs':=Finset.mem_range.1 hs
        rw [←Finset.sum_filter]
        have zQr:Finset.Ico (s+1) (s+1+L)⊆
            (Finset.range (n+L)).filter (fun m=>s+1<=m):=by
          intro m hm
          simp only [Finset.mem_Ico] at hm
          simp only [Finset.mem_filter,Finset.mem_range]
          omega
        calc ∑ l∈Finset.range L,f (s+1+l)=∑ m∈Finset.Ico (s+1) (s+1+L),f m:=by
              rw [Finset.sum_Ico_eq_sum_range];simp
          _<=_:=Finset.sum_le_sum_of_subset_of_nonneg zQr (fun m _ _=>hf m)
    _ = ∑ m∈Finset.range (n+L),∑ s∈Finset.range n,if s+1<=m then f m else 0:=
        Finset.sum_comm
    _ ≤ ∑ m∈Finset.range (n+L),(m:ℝ)*f m:=by
        refine Finset.sum_le_sum fun m _=>?_
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hf m)
        have zQr:(Finset.range n).filter (fun s=>s+1<=m)⊆Finset.range m:=by
          intro s hs
          simp only [Finset.mem_filter,Finset.mem_range] at hs ⊢
          omega
        have:=Finset.card_le_card zQr
        rw [Finset.card_range] at this
        exact_mod_cast this
theorem zQea (n L:ℕ) (c d:ℕ->ℂ) (hc0:c 0=1)
    (hcd:∀ m:ℕ,∑ i∈Finset.range (m+1),c i*d (m-i)=if m=0 then 1 else 0)
    (D:ℝ) (hD0:0<=D) (hdD:∀ N,∑ m∈Finset.range N, ‖d m‖ <=D):
    ‖(Matrix.of fun j k:Fin n=>
        ∑ l∈Finset.range (n+L),cc c l j*conj (cc c l k)).det‖
       <=Real.exp (D^2*∑ j:Fin n,∑ l:Fin L, ‖cc c (n+l) j‖ ^2):=by
  classical
  set T:Matrix (Fin n) (Fin n) ℂ:=Matrix.of fun j l=>cc c l j with hT
  set Ti:Matrix (Fin n) (Fin n) ℂ:=Matrix.of fun j l=>cc d l j with hTi
  set B:Matrix (Fin n) (Fin L) ℂ:=Matrix.of fun j l=>cc c (n+l) j with hB
  have hTTi:T*Ti=1:=by
    ext j k
    rw [Matrix.mul_apply,Matrix.one_apply]
    simp only [hT,hTi,Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun l=>cc c l j*cc d k l) n,
      zQgr c d hcd j k n k.2]
    simp [Fin.ext_iff]
  have zQo3:T.det=1:=by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _=>?_
      simp [hT,cc,hc0]
    · intro i j hij
      have:¬(i:ℕ)<=j:=by simp only [id] at hij;omega
      simp only [hT,Matrix.of_apply,cc]
      rw [if_neg this]
  have zQ2c:(Matrix.of fun j k:Fin n=>
        ∑ l∈Finset.range (n+L),cc c l j*conj (cc c l k))=T*Tᴴ+B*Bᴴ:=by
    ext j k
    simp only [Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      hT,hB,Complex.star_def]
    rw [Finset.sum_range_add,Fin.sum_univ_eq_sum_range (fun l=>cc c l j*conj (cc c l k)) n,
      Fin.sum_univ_eq_sum_range (fun l=>cc c (n+l) j*conj (cc c (n+l) k)) L]
  set K:Matrix (Fin n) (Fin L) ℂ:=Ti*B with hK
  have hfac :T*Tᴴ+B*Bᴴ=T*(1+K*Kᴴ)*Tᴴ:=by
    have hKK:T*(K*Kᴴ)*Tᴴ=B*Bᴴ:=by
      rw [hK,Matrix.conjTranspose_mul]
      calc T*(Ti*B*(Bᴴ*Tiᴴ))*Tᴴ=(T*Ti)*B*Bᴴ*(Tiᴴ*Tᴴ):=by
            simp only [Matrix.mul_assoc]
        _=(T*Ti)*B*Bᴴ*(T*Ti)ᴴ:=by rw [Matrix.conjTranspose_mul]
        _=B*Bᴴ:=by rw [hTTi];simp
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hKK]
  rw [zQ2c,hfac,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,zQo3]
  simp only [one_mul,star_one,mul_one]
  have hpsd:(1+K*Kᴴ).PosSemidef:=
    Matrix.PosSemidef.one.add (Matrix.posSemidef_self_mul_conjTranspose K)
  refine (zQ65 _ hpsd).trans (Real.exp_le_exp.2 ?_)
  have htr:(1+K*Kᴴ).trace.re-n=∑ j:Fin n,∑ l:Fin L, ‖K j l‖ ^2:=by
    rw [Matrix.trace_add,Matrix.trace_one,Complex.add_re]
    simp only [Fintype.card_fin,Complex.natCast_re,add_sub_cancel_left]
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.re_sum,zQfb]
  rw [htr]
  have hrow:∀ j:Fin n,∑ i:Fin n, ‖Ti j i‖ <=D:=by
    intro j
    simp only [hTi,Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i=> ‖cc d i j‖) n]
    exact (zQlc d n j j.2.le).trans (hdD n)
  have hcol:∀ i:Fin n,∑ j:Fin n, ‖Ti j i‖ <=D:=by
    intro i
    simp only [hTi,Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j=> ‖cc d i j‖) n]
    exact (zQld d n i i.2).trans (hdD n)
  calc ∑ j:Fin n,∑ l:Fin L, ‖K j l‖ ^2=∑ l:Fin L,∑ j:Fin n, ‖K j l‖ ^2:=
        Finset.sum_comm
    _ ≤ ∑ l:Fin L,D^2*∑ i:Fin n, ‖B i l‖ ^2:=by
        refine Finset.sum_le_sum fun l _=>?_
        simp only [hK,Matrix.mul_apply]
        exact zQj1 (fun j i=>Ti j i) D hD0 hrow hcol (fun i=>B i l)
    _ = D^2*∑ j:Fin n,∑ l:Fin L, ‖cc c (n+l) j‖ ^2:=by
        simp only [hB,Matrix.of_apply]
        rw [←Finset.mul_sum,Finset.sum_comm]
end OMA.WDCToep
open scoped BigOperators ComplexConjugate ComplexOrder
open Matrix Finset MeasureTheory
namespace OMA.WDCToep
lemma zQ3r (x:ℂ) (hx:x.im=0) (θ:ℝ):
 ‖Complex.exp (x*θ*Complex.I)‖ =1:=by
 rw [Complex.norm_exp]
 simp [Complex.mul_re,Complex.mul_im,hx]
theorem zQa6 (N:ℤ):
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,Complex.exp ((N:ℂ)*θ*Complex.I)=
      if N=0 then (2*Real.pi:ℂ) else 0:=by
  rw [←integral_Ioc_eq_integral_Ioo,
     <-intervalIntegral.integral_of_le (by linarith [Real.pi_pos]:-Real.pi<=Real.pi)]
  split_ifs with h
  · subst h
    simp
    ring
  · have hc :(N:ℂ)*Complex.I≠0:=
      mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have e1:∀ θ:ℝ,(N:ℂ)*θ*Complex.I=(N*Complex.I)*θ:=fun θ=>by ring
    simp_rw [e1]
    rw [integral_exp_mul_complex hc]
    have e:Complex.exp ((N:ℂ)*Complex.I*((Real.pi:ℝ):ℂ))=
        Complex.exp ((N:ℂ)*Complex.I*((-Real.pi:ℝ):ℂ)):=by
      rw [show (N:ℂ)*Complex.I*((Real.pi:ℝ):ℂ)=
          (N:ℂ)*Complex.I*((-Real.pi:ℝ):ℂ)+N*(2*Real.pi*Complex.I) by
            push_cast;ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
    rw [e,sub_self,zero_div]
theorem zQbt (c:ℕ->ℂ) (hc:Summable fun m=> ‖c m‖) (j k:ℕ) (θ:ℝ):
    ((‖∑' m,c m*Complex.exp (m*θ*Complex.I)‖ ^2:ℝ):ℂ)*
        Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)
      =∑' p:ℕ×ℕ,c p.1*conj (c p.2)*
          Complex.exp ((((p.1:ℤ)+j-p.2-k:ℤ):ℂ)*θ*Complex.I):=by
  have ha:Summable fun m=> ‖c m*Complex.exp (m*θ*Complex.I)‖ :=by
    refine hc.congr fun m=>?_
    rw [norm_mul,zQ3r _ (by simp),mul_one]
  have hb:Summable fun m=> ‖conj (c m)*Complex.exp (-(m*θ*Complex.I))‖ :=by
    refine hc.congr fun m=>?_
    rw [norm_mul,Complex.norm_conj,Complex.norm_exp]
    simp
  have zQ1r:conj (∑' m,c m*Complex.exp (m*θ*Complex.I))
      =∑' m,conj (c m)*Complex.exp (-(m*θ*Complex.I)):=by
    rw [Complex.conj_tsum]
    congr 1
    funext m
    rw [map_mul,<-Complex.exp_conj]
    congr 2
    simp [map_mul]
  rw [←Complex.normSq_eq_norm_sq,<-Complex.mul_conj,zQ1r,
    tsum_mul_tsum_of_summable_norm ha hb,<-tsum_mul_right]
  congr 1
  funext p
  calc c p.1*Complex.exp (p.1*θ*Complex.I)*
          (conj (c p.2)*Complex.exp (-(p.2*θ*Complex.I)))*
          Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)
        = c p.1*conj (c p.2)*(Complex.exp (p.1*θ*Complex.I)*
          Complex.exp (-(p.2*θ*Complex.I))*
          Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)):=by ring
    _ = _:=by
        rw [←Complex.exp_add,<-Complex.exp_add]
        congr 2
        push_cast
        ring
theorem zQj2 (c:ℕ->ℂ) (hc:Summable fun m=> ‖c m‖) (j k:ℕ):
 (2*Real.pi:ℂ)⁻¹*∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ((‖∑' m,c m*Complex.exp (m*θ*Complex.I)‖ ^2:ℝ):ℂ)*
         Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)
  =∑' p:ℕ×ℕ,if ((p.1:ℤ)+j-p.2-k:ℤ)=0 then c p.1*conj (c p.2) else 0:=by
 set G:ℕ×ℕ->ℝ->ℂ:=fun p θ=>c p.1*conj (c p.2)*
     Complex.exp ((((p.1:ℤ)+j-p.2-k:ℤ):ℂ)*θ*Complex.I) with hG
 have zQmp:∀ p θ, ‖G p θ‖ = ‖c p.1‖ * ‖c p.2‖ :=by
  intro p θ
  simp only [hG]
  rw [norm_mul,norm_mul,Complex.norm_conj,zQ3r _ (by simp),mul_one]
 have hint:∀ p,Integrable (G p) (volume.restrict (Set.Ioo (-Real.pi) Real.pi)):=by
  intro p
  have zQ5q:Continuous (G p):=by simp only [hG];fun_prop
  exact (zQ5q.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
 have zQhc:Summable fun p:ℕ×ℕ=> ‖c p.1‖ * ‖c p.2‖ :=by
  have:=summable_mul_of_summable_norm (f:=fun m=> ‖c m‖) (g:=fun m=> ‖c m‖)
   (by simpa using hc) (by simpa using hc)
  simpa using this
 have hvol:volume.real (Set.Ioo (-Real.pi) Real.pi)=2*Real.pi:=by
  rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
  ring
 have zQjp:∀ p,∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖G p θ‖
  = ‖c p.1‖ * ‖c p.2‖ *(2*Real.pi):=by
  intro p
  simp_rw [zQmp]
  rw [setIntegral_const,smul_eq_mul,hvol]
  ring
 have hsum:Summable fun p=>∫ θ in Set.Ioo (-Real.pi) Real.pi, ‖G p θ‖ :=by
  simp_rw [zQjp]
  exact zQhc.mul_right _
 have hpt:∀ θ:ℝ,((‖∑' m,c m*Complex.exp (m*θ*Complex.I)‖ ^2:ℝ):ℂ)*
        Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)=∑' p,G p θ:=
  fun θ=>zQbt c hc j k θ
 simp_rw [hpt]
 rw [←integral_tsum_of_summable_integral_norm hint hsum,<-tsum_mul_left]
 congr 1
 funext p
 simp only [hG]
 rw [integral_const_mul,zQa6]
 have hpi:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 split_ifs with h
 · field_simp
 · simp
theorem zQeb (c:ℕ->ℂ) (hc:Summable fun m=> ‖c m‖) (j k:ℕ):
    HasSum (fun l=>cc c l j*conj (cc c l k))
      ((2 *Real.pi:ℂ)⁻¹*∫ θ in Set.Ioo (-Real.pi) Real.pi,
        ((‖∑' m,c m*Complex.exp (m*θ*Complex.I)‖ ^2:ℝ):ℂ)*
          Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)):=by
  rw [zQj2 c hc j k]
  set f:ℕ×ℕ->ℂ:=fun p=>
    if ((p.1:ℤ)+j-p.2-k:ℤ)=0 then c p.1*conj (c p.2) else 0 with hf
  have hfs:Summable f:=by
    have zQhc:Summable fun p:ℕ×ℕ=> ‖c p.1‖ * ‖c p.2‖ :=by
      have:=summable_mul_of_summable_norm (f:=fun m=> ‖c m‖) (g:=fun m=> ‖c m‖)
        (by simpa using hc) (by simpa using hc)
      simpa using this
    refine Summable.of_norm_bounded zQhc fun p=>?_
    simp only [hf]
    split_ifs
    · rw [norm_mul,Complex.norm_conj]
    · simp;positivity
  set m0:=max j k with hm0
  set g:ℕ->ℕ×ℕ:=fun t=>(t+m0-j,t+m0-k) with hg
  have zQo4:Function.Injective g:=by
    intro a b hab
    simp only [hg,Prod.mk.injEq] at hab
    omega
  have zQo5:∀ p∉Set.range g,f p=0:=by
    intro p hp
    simp only [hf]
    rw [if_neg]
    intro h0
    apply hp
    refine ⟨p.1+j-m0,?_⟩
    simp only [hg]
    ext<;>simp<;>omega
  have h1:HasSum (f∘g) (∑' p,f p):=(zQo4.hasSum_iff zQo5).2 hfs.hasSum
  have h2:HasSum (fun t=>cc c (t+m0) j*conj (cc c (t+m0) k)) (∑' p,f p):=by
    convert h1 using 1
    funext t
    simp only [Function.comp,hf,hg,cc]
    have e1:j<=t+m0:=by omega
    have e2:k<=t+m0:=by omega
    rw [if_pos e1,if_pos e2,if_pos (by omega)]
  have h0:∑ i∈Finset.range m0,cc c i j*conj (cc c i k)=0:=by
    refine Finset.sum_eq_zero fun i hi=>?_
    have hi':=Finset.mem_range.1 hi
    by_cases hij:j<=i
    · have:¬k<=i:=by omega
      simp [cc,this]
    · simp [cc,hij]
  rw [←hasSum_nat_add_iff' m0,h0,sub_zero]
  exact h2
end OMA.WDCToep
open scoped BigOperators ComplexConjugate ComplexOrder
open Matrix Finset MeasureTheory Filter Topology
namespace OMA.WDCToep
theorem zQec (c:ℕ->ℂ) (hcH:Summable fun m:ℕ=>(m:ℝ)* ‖c m‖ ^2) (n L:ℕ):
 ∑ j:Fin n,∑ l:Fin L, ‖cc c (n+l) j‖ ^2<=∑' m:ℕ,(m:ℝ)* ‖c m‖ ^2:=by
 have e:∑ j:Fin n,∑ l:Fin L, ‖cc c (n+l) j‖ ^2
  =∑ s∈Finset.range n,∑ l∈Finset.range L, ‖c (s+1+l)‖ ^2:=by
  rw [←Finset.sum_range_reflect (fun s=>∑ l∈Finset.range L, ‖c (s+1+l)‖ ^2) n,
   Fin.sum_univ_eq_sum_range (fun j=>∑ l:Fin L, ‖cc c (n+l) j‖ ^2) n]
  refine Finset.sum_congr rfl fun j hj=>?_
  have hj':=Finset.mem_range.1 hj
  rw [Fin.sum_univ_eq_sum_range (fun l=> ‖cc c (n+l) j‖ ^2) L]
  refine Finset.sum_congr rfl fun l _=>?_
  have h1:j<=n+l:=by omega
  simp only [cc,h1,if_true]
  congr 3
  omega
 rw [e]
 refine (zQkm (fun m=> ‖c m‖ ^2) (fun m=>by positivity) n L).trans ?_
 exact hcH.sum_le_tsum _ (fun m _=>by positivity)
theorem zQfc (n:ℕ) (c d:ℕ->ℂ) (hc0:c 0=1) (hc:Summable fun m=> ‖c m‖) (hcH:Summable fun m:ℕ=>(m:ℝ)* ‖c m‖ ^2) (hd:Summable fun m=> ‖d m‖) (hcd:∀ m:ℕ,∑ i∈Finset.range (m+1),c i*d (m-i)=if m=0 then 1 else 0): ‖(Matrix.of fun j k:Fin n=>(2*Real.pi:ℂ)⁻¹*∫ θ in Set.Ioo (-Real.pi) Real.pi,((‖∑' m,c m*Complex.exp (m*θ*Complex.I)‖ ^2:ℝ):ℂ)*Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)).det‖ <=Real.exp ((∑' m:ℕ,(m:ℝ)* ‖c m‖ ^2)*(∑' m, ‖d m‖)^2):=by
  set M:Matrix (Fin n) (Fin n) ℂ:=Matrix.of fun j k:Fin n=>(2*Real.pi:ℂ)⁻¹*
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,((‖∑' m,c m*Complex.exp (m*θ*Complex.I)‖ ^2:ℝ):ℂ)*
      Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I) with hM
  set D:ℝ:=∑' m, ‖d m‖ with hD
  set H:ℝ:=∑' m:ℕ,(m:ℝ)* ‖c m‖ ^2 with hH
  have hD0:0<=D:=tsum_nonneg fun _=>norm_nonneg _
  have hdD:∀ N,∑ m∈Finset.range N, ‖d m‖ <=D:=
    fun N=>hd.sum_le_tsum _ (fun _ _=>norm_nonneg _)
  set ML:ℕ->Matrix (Fin n) (Fin n) ℂ:=fun L=>Matrix.of fun j k:Fin n=>
    ∑ l∈Finset.range (n+L),cc c l j*conj (cc c l k) with hML
  have hent:∀ j k:Fin n,HasSum (fun l=>cc c l j*conj (cc c l k)) (M j k):=by
    intro j k
    simpa [hM] using zQeb c hc j k
  have hnat:Tendsto (fun L:ℕ=>n+L) atTop atTop:=
    Filter.tendsto_atTop_atTop.2 fun b=>⟨b,fun a ha=>by omega⟩
  have hlim:Tendsto ML atTop (𝓝 M):=by
    refine tendsto_pi_nhds.2 fun j=>tendsto_pi_nhds.2 fun k=>?_
    exact ((hent j k).tendsto_sum_nat).comp hnat
  have hdet:Tendsto (fun L=> ‖(ML L).det‖) atTop (𝓝 ‖M.det‖):=
    ((continuous_norm.comp (continuous_id.matrix_det)).tendsto M).comp hlim
  refine le_of_tendsto' hdet fun L=>?_
  refine (zQea n L c d hc0 hcd D hD0 hdD).trans (Real.exp_le_exp.2 ?_)
  rw [mul_comm H]
  exact mul_le_mul_of_nonneg_left (zQec c hcH n L) (by positivity)
end OMA.WDCToep
end
section
open MeasureTheory Set Complex Filter
open OMA.S_arxiv_2409_03687
open scoped Real ComplexConjugate ENNReal
namespace OMA.AB
noncomputable local instance instMSUB (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUB (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {n:ℕ}
noncomputable def hm (g:ℝ->ℂ) (n:ℕ):Matrix (Fin n) (Fin n) ℂ:=
 Matrix.of fun j k:Fin n=>(2*Real.pi:ℂ)⁻¹*∫ θ in Set.Ioo (-Real.pi) Real.pi,
  g θ*Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)
def zQ88:Prop:=∀ (n:ℕ) (c d:ℕ->ℂ),c 0=1->(Summable fun m=> ‖c m‖)->
 (Summable fun m:ℕ=>(m:ℝ)* ‖c m‖ ^2)->(Summable fun m=> ‖d m‖)->
 (∀ m:ℕ,∑ i∈Finset.range (m+1),c i*d (m-i)=if m=0 then 1 else 0)->
 ‖(Matrix.of fun j k:Fin n=>(2*Real.pi:ℂ)⁻¹*∫ θ in Set.Ioo (-Real.pi) Real.pi,
    ((‖∑' m,c m*Complex.exp (m*θ*Complex.I)‖ ^2:ℝ):ℂ)*
     Complex.exp ((((j:ℤ)-(k:ℤ):ℤ):ℂ)*θ*Complex.I)).det‖ <=
 Real.exp ((∑' m:ℕ,(m:ℝ)* ‖c m‖ ^2)*(∑' m, ‖d m‖)^2)
theorem zQed (g:ℝ->ℂ) (hg:Continuous g):
    ((n.factorial:ℂ)*(2*Real.pi)^n)⁻¹*
      ∫ θ in Set.univ.pi (fun _:Fin n=>Set.Ioo (-Real.pi) Real.pi),
        (∏ j,g (θ j))*∏ i:Fin n,∏ j∈Finset.Ioi i,
          ((Complex.normSq (Complex.exp (θ i*Complex.I)-Complex.exp (θ j*Complex.I)):ℝ):ℂ)=
    (hm g n).det:=
  OMA.HE.zQn0 g hg
theorem zQb3 (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) (f:Matrix.unitaryGroup (Fin n) ℂ->ℝ≥0∞) (hf:Measurable f)
    (hcl:∀ g V:Matrix.unitaryGroup (Fin n) ℂ,f (g*V*g⁻¹)=f V)
    (g:ℝ->ℝ) (hg:Continuous g) (hg0:∀ t,0<=g t)
    (zQ42:∀ θ:Fin n->ℝ,f (OMA.WeylU.zQd θ)=ENNReal.ofReal (∏ j,g (θ j))):
    ∫⁻ U,f U ∂μ=ENNReal.ofReal ((hm (fun t=>((g t:ℝ):ℂ)) n).det.re):=by
  set F:(Fin n->ℝ)->ℝ:=fun θ=>(∏ j,g (θ j))*OMA.WeylU.Vf θ with hF
  have hVf0:∀ θ:Fin n->ℝ,0<=OMA.WeylU.Vf θ:=fun θ=>
    Finset.prod_nonneg fun i _=>Finset.prod_nonneg fun j _=>Complex.normSq_nonneg _
  have hF0:∀ θ,0<=F θ:=fun θ=>mul_nonneg (Finset.prod_nonneg fun j _=>hg0 _) (hVf0 θ)
  have hFc:Continuous F:=by
    refine (continuous_finset_prod _ fun j _=>hg.comp (continuous_apply j)).mul ?_
    unfold OMA.WeylU.Vf
    refine continuous_finset_prod _ fun i _=>continuous_finset_prod _ fun j _=>?_
    exact Complex.continuous_normSq.comp
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply i)).mul
        continuous_const)).sub
       (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply j)).mul
        continuous_const)))
  have hFi:IntegrableOn F (Set.univ.pi fun _:Fin n=>Set.Ioo (-Real.pi) Real.pi):=
    (hFc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _=>isCompact_Icc)).mono_set
      (Set.pi_mono fun _ _=>Set.Ioo_subset_Icc_self)
  rw [OMA.Weyl.zQ3s n μ zQ8 f hf hcl]
  have h1:∫⁻ θ in Set.univ.pi (fun _:Fin n=>Set.Ioo (-Real.pi) Real.pi),
      f (OMA.WeylU.zQd θ)*ENNReal.ofReal (OMA.WeylU.Vf θ)=
      ENNReal.ofReal (∫ θ in Set.univ.pi (fun _:Fin n=>Set.Ioo (-Real.pi) Real.pi),F θ):=by
    rw [ofReal_integral_eq_lintegral_ofReal hFi (Filter.Eventually.of_forall hF0)]
    refine lintegral_congr fun θ=>?_
    rw [zQ42,hF,<-ENNReal.ofReal_mul (Finset.prod_nonneg fun j _=>hg0 _)]
  rw [h1]
  have e:=zQed (n:=n) (fun t=>((g t:ℝ):ℂ)) (Complex.continuous_ofReal.comp hg)
  beta_reduce at e
  have h2:∫ θ in Set.univ.pi (fun _:Fin n=>Set.Ioo (-Real.pi) Real.pi),
      (∏ j,((g (θ j):ℝ):ℂ))*∏ i:Fin n,∏ j∈Finset.Ioi i,
        ((Complex.normSq (Complex.exp (θ i*Complex.I)-Complex.exp (θ j*Complex.I)):ℝ):ℂ)=
      ((∫ θ in Set.univ.pi (fun _:Fin n=>Set.Ioo (-Real.pi) Real.pi),F θ:ℝ):ℂ):=by
    rw [←integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ=>?_)
    simp only [hF,OMA.WeylU.Vf,Complex.ofReal_mul,Complex.ofReal_prod]
  rw [h2] at e
  have ha:0<(n.factorial:ℝ)*(2*Real.pi)^n:=by positivity
  have hdet:(hm (fun t=>((g t:ℝ):ℂ)) n).det=
      ((((n.factorial:ℝ)*(2*Real.pi)^n)⁻¹*
        ∫ θ in Set.univ.pi (fun _:Fin n=>Set.Ioo (-Real.pi) Real.pi),F θ:ℝ):ℂ):=by
    rw [←e]
    simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
  rw [hdet,Complex.ofReal_re,ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
    ENNReal.ofReal_inv_of_pos ha]
lemma zQ4q {w:ℂ} (hw: ‖w‖ <1) (t:ℝ):1-w*Complex.exp (-(t*Complex.I))≠0:=by
  intro h
  have h1:w*Complex.exp (-(t*Complex.I))=1:=by linear_combination-h
  have h2: ‖w*Complex.exp (-(t*Complex.I))‖ = ‖w‖ :=by
    rw [norm_mul,show-((t:ℂ)*Complex.I)=((-t:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.norm_exp_ofReal_mul_I,mul_one]
  rw [h1,norm_one] at h2
  linarith
lemma zQ2r (w:ℂ):
 Continuous fun U:Matrix.unitaryGroup (Fin n) ℂ=>characteristic U w:=
 OMA.PR.zQ22.comp (continuous_id.prodMk continuous_const)
theorem zQ66 (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
 (zQ8:μ.IsMulLeftInvariant) {w:ℂ} (hw: ‖w‖ <1) (s:ℝ):
 ∫⁻ U,ENNReal.ofReal (‖characteristic U w‖ ^s) ∂μ=
  ENNReal.ofReal ((hm (fun t=>((‖1-w*Complex.exp (-(t*Complex.I))‖ ^s:ℝ):ℂ)) n).det.re):=by
 refine zQb3 μ zQ8 _ ?_ ?_ (fun t=> ‖1-w*Complex.exp (-(t*Complex.I))‖ ^s) ?_ ?_ ?_
 · exact Measurable.ennreal_ofReal ((zQ2r w).norm.measurable.pow_const s)
 · intro g V
   simp only [OMA.PR.zQ5k]
 · refine Continuous.rpow_const (Continuous.norm (continuous_const.sub (continuous_const.mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)))))
    fun t=>Or.inl ?_
   exact norm_ne_zero_iff.mpr (zQ4q hw t)
 · intro t
   exact Real.rpow_nonneg (norm_nonneg _) _
 · intro θ
   show ENNReal.ofReal (‖characteristic (OMA.WeylU.zQd θ) w‖ ^s)=
    ENNReal.ofReal (∏ j, ‖1-w*Complex.exp (-(θ j*Complex.I))‖ ^s)
   rw [OMA.SR.zQ2g,norm_prod,
    Real.finsetProd_rpow _ _ (fun i _=>norm_nonneg _)]
noncomputable def cB (w:ℂ) (P:ℕ) (m:ℕ):ℂ:=(P.choose m:ℂ)*(-(conj w))^m
noncomputable def dB (w:ℂ) (k:ℕ) (m:ℕ):ℂ:=((m+k).choose k:ℂ)*(conj w)^m
lemma zQ71 (N i:ℕ):
    PowerSeries.coeff i ((1-PowerSeries.X:PowerSeries ℂ)^N)=(N.choose i:ℂ)*(-1)^i:=by
  have e:∀ j:ℕ,(-PowerSeries.X:PowerSeries ℂ)^j*1^(N-j)*(N.choose j:PowerSeries ℂ)=
      PowerSeries.C ((N.choose j:ℂ)*(-1)^j)*PowerSeries.X^j:=by
    intro j
    rw [neg_pow,one_pow,mul_one,map_mul,map_pow,map_neg,map_one,map_natCast]
    ring
  rw [←neg_add_eq_sub,add_pow,map_sum]
  simp_rw [e,PowerSeries.coeff_C_mul_X_pow]
  simp only [Finset.sum_ite_eq,Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
lemma zQfd (k m:ℕ):
    ∑ i∈Finset.range (m+1),((k+1).choose i:ℂ)*(-1)^i*((m-i+k).choose k:ℂ)=
      if m=0 then 1 else 0:=by
  have h:=(PowerSeries.invOneSubPow ℂ (k+1)).inv_val
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose] at h
  have h2:=congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
  simp only [PowerSeries.coeff_mk,zQ71] at h2
  refine Eq.trans (Finset.sum_congr rfl fun i _=>?_) h2
  rw [add_comm (m-i) k]
lemma zQfq (w:ℂ) (k m:ℕ):
    ∑ i∈Finset.range (m+1),cB w (k+1) i*dB w k (m-i)=if m=0 then 1 else 0:=by
  have e:∀ i∈Finset.range (m+1),cB w (k+1) i*dB w k (m-i)=
      (conj w)^m*(((k+1).choose i:ℂ)*(-1)^i*((m-i+k).choose k:ℂ)):=by
    intro i hi
    have him:i+(m-i)=m:=by rw [Finset.mem_range] at hi;omega
    have hp:(conj w)^m=(conj w)^i*(conj w)^(m-i):=by rw [←pow_add,him]
    simp only [cB,dB]
    rw [hp,neg_pow]
    ring
  rw [Finset.sum_congr rfl e,<-Finset.mul_sum,zQfd]
  split_ifs with h
  · subst h;simp
  · simp
lemma zQkn (w:ℂ) (k m:ℕ):
    ∑ i∈Finset.range (m+1),dB w k i*cB w (k+1) (m-i)=if m=0 then 1 else 0:=by
  calc ∑ i∈Finset.range (m+1),dB w k i*cB w (k+1) (m-i)
      = ∑ j∈Finset.range (m+1),dB w k (m+1-1-j)*cB w (k+1) (m-(m+1-1-j)):=
        (Finset.sum_range_reflect (fun i=>dB w k i*cB w (k+1) (m-i)) (m+1)).symm
    _ = ∑ j∈Finset.range (m+1),cB w (k+1) j*dB w k (m-j):=by
        refine Finset.sum_congr rfl fun j hj=>?_
        have:j<=m:=by rw [Finset.mem_range] at hj;omega
        rw [show m+1-1-j=m-j by omega,show m-(m-j)=j by omega,mul_comm]
    _=_:=zQfq w k m
lemma zQko (w:ℂ) (P:ℕ):cB w P 0=1:=by simp [cB]
lemma zQkp (w:ℂ) (k:ℕ):dB w k 0=1:=by simp [dB]
lemma zQ4r (w:ℂ) (P:ℕ) {m:ℕ} (hm:m∉Finset.range (P+1)):cB w P m=0:=by
 rw [Finset.mem_range,not_lt] at hm
 simp only [cB,Nat.choose_eq_zero_of_lt (show P< m by omega),Nat.cast_zero,zero_mul]
lemma zQ9d (w:ℂ) (P:ℕ):Summable fun m=> ‖cB w P m‖ :=
 summable_of_ne_finset_zero (s:=Finset.range (P+1)) fun m hm=>by
  rw [zQ4r w P hm,norm_zero]
lemma zQd3 (w:ℂ) (P:ℕ):Summable fun m:ℕ=>(m:ℝ)* ‖cB w P m‖ ^2:=
 summable_of_ne_finset_zero (s:=Finset.range (P+1)) fun m hm=>by
  rw [zQ4r w P hm,norm_zero];ring
lemma zQbu (w:ℂ) (k m:ℕ): ‖dB w k m‖ =((m+k).choose k:ℝ)* ‖w‖ ^m:=by
 simp only [dB,norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_conj]
lemma zQ9e {w:ℂ} (hw: ‖w‖ <1) (k:ℕ):Summable fun m=> ‖dB w k m‖ :=by
 simp_rw [zQbu]
 exact summable_choose_mul_geometric_of_norm_lt_one k (r:= ‖w‖)
  (by rwa [Real.norm_of_nonneg (norm_nonneg _)])
lemma zQkq {w:ℂ} (hw: ‖w‖ <1) (k:ℕ):∑' m, ‖dB w k m‖ =1/(1- ‖w‖)^(k+1):=by
 simp_rw [zQbu]
 exact tsum_choose_mul_geometric_of_norm_lt_one k (r:= ‖w‖)
  (by rwa [Real.norm_of_nonneg (norm_nonneg _)])
lemma zQd4 {w:ℂ} (hw: ‖w‖ <1) (k:ℕ):
    Summable fun m:ℕ=>(m:ℝ)* ‖dB w k m‖ ^2:=by
  set ρ:=Real.sqrt ‖w‖ with hρ
  have hρ0:0<=ρ:=Real.sqrt_nonneg _
  have hρ1:ρ<1:=by rw [hρ,Real.sqrt_lt' one_pos];simpa using hw
  have hρ2:ρ^2= ‖w‖ :=Real.sq_sqrt (norm_nonneg _)
  have hsA:=summable_choose_mul_geometric_of_norm_lt_one k (r:=ρ)
    (by rwa [Real.norm_of_nonneg hρ0])
  set A:=∑' m:ℕ,((m+k).choose k:ℝ)*ρ^m with hA
  have hle:∀ m:ℕ,((m+k).choose k:ℝ)*ρ^m<=A:=fun m=>
    hsA.le_tsum m (fun j _=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _))
  have hgeo:Summable fun m:ℕ=>(m:ℝ)^1* ‖w‖ ^m:=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg (norm_nonneg _)])
  refine Summable.of_nonneg_of_le (fun m=>by positivity) (fun m=>?_) (hgeo.mul_left (A^2))
  rw [zQbu,pow_one]
  have h1:(((m+k).choose k:ℝ)* ‖w‖ ^m)^2=
      (((m+k).choose k:ℝ)*ρ^m)^2* ‖w‖ ^m:=by
    rw [←hρ2];ring
  rw [h1]
  have h2:(((m+k).choose k:ℝ)*ρ^m)^2<=A^2:=
    pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _)) (hle m) 2
  have h3:0<=(m:ℝ)* ‖w‖ ^m:=by positivity
  calc (m:ℝ)*((((m+k).choose k:ℝ)*ρ^m)^2* ‖w‖ ^m)
      =(((m+k).choose k:ℝ)*ρ^m)^2*((m:ℝ)* ‖w‖ ^m):=by ring
    _<=A^2*((m:ℝ)* ‖w‖ ^m):=mul_le_mul_of_nonneg_right h2 h3
lemma zQ4l (w:ℂ) (t:ℝ):
 ‖1-conj w*Complex.exp (t*Complex.I)‖ = ‖1-w*Complex.exp (-(t*Complex.I))‖ :=by
 rw [←Complex.norm_conj (1-w*Complex.exp (-(t*Complex.I))),map_sub,map_one,map_mul,
    <-Complex.exp_conj,map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_neg]
lemma zQkr (w:ℂ) (P:ℕ) (t:ℝ):
 ∑' m,cB w P m*Complex.exp (m*t*Complex.I)=(1-conj w*Complex.exp (t*Complex.I))^P:=by
 rw [tsum_eq_sum (s:=Finset.range (P+1)) (fun m hm=>by rw [zQ4r w P hm,zero_mul])]
 rw [show (1:ℂ)-conj w*Complex.exp (t*Complex.I)=
  -(conj w)*Complex.exp (t*Complex.I)+1 by ring,add_pow]
 refine Finset.sum_congr rfl fun m _=>?_
 simp only [cB,one_pow,mul_one]
 rw [show (m:ℂ)*t*Complex.I=m*(t*Complex.I) by ring,Complex.exp_nat_mul,mul_pow]
 ring
lemma zQfe {w:ℂ} (hw: ‖w‖ <1) (k:ℕ) (t:ℝ):
    ∑' m,dB w k m*Complex.exp (m*t*Complex.I)=
      1/(1-conj w*Complex.exp (t*Complex.I))^(k+1):=by
  have hr: ‖conj w*Complex.exp (t*Complex.I)‖ <1:=by
    rw [norm_mul,Complex.norm_conj,Complex.norm_exp_ofReal_mul_I,mul_one];exact hw
  rw [←(hasSum_choose_mul_geometric_of_norm_lt_one k hr).tsum_eq]
  congr 1
  funext m
  simp only [dB]
  rw [show (m:ℂ)*t*Complex.I=m*(t*Complex.I) by ring,Complex.exp_nat_mul,mul_pow]
  ring
lemma zQj3 (w:ℂ) (k:ℕ) (t:ℝ):
 ‖1-w*Complex.exp (-(t*Complex.I))‖ ^((2*(k+1):ℕ):ℝ)=
      ‖∑' m,cB w (k+1) m*Complex.exp (m*t*Complex.I)‖ ^2:=by
 rw [zQkr,Real.rpow_natCast,norm_pow,zQ4l]
 ring
lemma zQj4 {w:ℂ} (hw: ‖w‖ <1) (k:ℕ) (t:ℝ):
 ‖1-w*Complex.exp (-(t*Complex.I))‖ ^(-((2*(k+1):ℕ):ℝ))=
      ‖∑' m,dB w k m*Complex.exp (m*t*Complex.I)‖ ^2:=by
 rw [zQfe hw,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,norm_div,norm_one,
  norm_pow,one_div,inv_pow,zQ4l]
 ring
theorem zQbv (hP2:zQ88) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ))
 [IsProbabilityMeasure μ] (zQ8:μ.IsMulLeftInvariant) (k:ℕ) {w:ℂ} (hw: ‖w‖ <1):
 ∫⁻ U,ENNReal.ofReal (‖characteristic U w‖ ^((2*(k+1):ℕ):ℝ)) ∂μ<=
  ENNReal.ofReal (Real.exp ((∑ m∈Finset.range (k+2),(m:ℝ)*((k+1).choose m:ℝ)^2)*
        (1/(1- ‖w‖)^(k+1))^2)):=by
 rw [zQ66 μ zQ8 hw]
 refine ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans ?_)
 have hfun:(fun t:ℝ=>((‖1-w*Complex.exp (-(t*Complex.I))‖ ^((2*(k+1):ℕ):ℝ):ℝ):ℂ))=
  fun t:ℝ=>((‖∑' m,cB w (k+1) m*Complex.exp (m*t*Complex.I)‖ ^2:ℝ):ℂ):=by
  funext t;rw [zQj3]
 rw [hfun]
 refine le_trans (hP2 n (cB w (k+1)) (dB w k) (zQko w _) (zQ9d w _) (zQd3 w _)
  (zQ9e hw k) (zQfq w k)) ?_
 rw [zQkq hw k]
 refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
 rw [tsum_eq_sum (s:=Finset.range (k+2)) (fun m hm=>by
  rw [zQ4r w (k+1) hm,norm_zero];ring)]
 refine Finset.sum_le_sum fun m _=>?_
 have hn: ‖cB w (k+1) m‖ =((k+1).choose m:ℝ)* ‖w‖ ^m:=by
  simp only [cB,norm_mul,Complex.norm_natCast,norm_pow,norm_neg,Complex.norm_conj]
 rw [hn]
 have h1: ‖w‖ ^m<=1:=pow_le_one₀ (norm_nonneg _) hw.le
 have h2:(((k+1).choose m:ℝ)* ‖w‖ ^m)^2<=((k+1).choose m:ℝ)^2:=by
  rw [mul_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h1)
 exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
theorem zQbw (hP2:zQ88) (k:ℕ) {z:ℂ} (hz: ‖z‖ <1):
    ∃ K :ℝ,∀ (n:ℕ) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)),IsProbabilityMeasure μ->
      μ.IsMulLeftInvariant->
      ∫⁻ U,ENNReal.ofReal (‖characteristic U z‖ ^(-((2*(k+1):ℕ):ℝ))) ∂μ<=
        ENNReal.ofReal K:=by
  refine ⟨Real.exp ((∑' m:ℕ,(m:ℝ)* ‖dB z k m‖ ^2)*(∑' m, ‖cB z (k+1) m‖)^2),
    fun n μ hμ zQ8=>?_⟩
  haveI:=hμ
  rw [zQ66 μ zQ8 hz]
  refine ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans ?_)
  have hfun:(fun t:ℝ=>
      ((‖1-z*Complex.exp (-(t*Complex.I))‖ ^(-((2*(k+1):ℕ):ℝ)):ℝ):ℂ))=
      fun t:ℝ=>((‖∑' m,dB z k m*Complex.exp (m*t*Complex.I)‖ ^2:ℝ):ℂ):=by
    funext t;rw [zQj4 hz]
  rw [hfun]
  exact hP2 n (dB z k) (cB z (k+1)) (zQkp z k) (zQ9e hz k) (zQd4 hz k)
    (zQ9d z _) (zQkn z k)
end OMA.AB
end
section
open MeasureTheory Set Complex Filter
open OMA.S_arxiv_2409_03687
open scoped Real ComplexConjugate ENNReal
namespace OMA.AB
noncomputable local instance instMSUC (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUC (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {n:ℕ}
noncomputable def nuC:Measure ℝ:=(ENNReal.ofReal (2*π))⁻¹•volume.restrict (Ioc 0 (2*π))
lemma zQ56:ENNReal.ofReal (2*π)≠0:=(ENNReal.ofReal_pos.mpr (by positivity)).ne'
instance:IsProbabilityMeasure nuC:=by
 constructor
 rw [nuC,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,smul_eq_mul]
 exact ENNReal.inv_mul_cancel zQ56 ENNReal.ofReal_ne_top
lemma zQee (f:ℝ->ℝ):∫ θ,f θ ∂nuC=(2*π)⁻¹*∫ θ in (0:ℝ)..2*π,f θ:=by
 rw [nuC,integral_smul_measure,intervalIntegral.integral_of_le (by positivity),
  ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
lemma zQ3u {f:ℝ->ℝ} (hf:Continuous f):Integrable f nuC:=by
 have h:IntegrableOn f (Icc 0 (2*π)):=hf.continuousOn.integrableOn_compact isCompact_Icc
 have h2:Integrable f (volume.restrict (Ioc 0 (2*π))):=h.mono_set Ioc_subset_Icc_self
 exact h2.smul_measure (ENNReal.inv_ne_top.mpr zQ56)
lemma zQgs (U:Matrix.unitaryGroup (Fin n) ℂ) (z:ℂ) {r:ℝ} (hr:0<r):
    ‖deriv (characteristic U) z‖ <=
      (2*π*r)⁻¹*∫ θ in (0:ℝ)..2*π, ‖characteristic U (circleMap z r θ)‖ :=by
  have hC:=((OMA.PR.zQ2h U).diffContOnCl
    (s:=Metric.ball z r)).deriv_eq_smul_circleIntegral hr
  have zQo6:(2*π*Complex.I:ℂ)≠0:=by simp [Real.pi_ne_zero,Complex.I_ne_zero]
  have hD:deriv (characteristic U) z=(2*π*Complex.I)⁻¹•
      ∮ w in C(z,r),(1/(w-z)^2)•characteristic U w:=by
    rw [hC,smul_smul,inv_mul_cancel₀ zQo6,one_smul]
  have hn: ‖(2*π*Complex.I:ℂ)‖ =2*π:=by
    rw [show (2*π*Complex.I:ℂ)=((2*π:ℝ):ℂ)*Complex.I by push_cast;ring,norm_mul,
      Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hD,norm_smul,norm_inv,hn]
  unfold circleIntegral
  have hle:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume)
    (f:=fun θ=>deriv (circleMap z r) θ•((1/(circleMap z r θ-z)^2)•
      characteristic U (circleMap z r θ))) (a:=0) (b:=2*π) (by positivity)
  have heq:∀ θ, ‖deriv (circleMap z r) θ•((1/(circleMap z r θ-z)^2)•
      characteristic U (circleMap z r θ))‖ =r⁻¹* ‖characteristic U (circleMap z r θ)‖ :=by
    intro θ
    have hr':r≠0:=hr.ne'
    rw [norm_smul,norm_smul,deriv_circleMap,circleMap_sub_center,norm_mul,norm_circleMap_zero,
      Complex.norm_I,mul_one,norm_div,norm_one,norm_pow,norm_circleMap_zero,abs_of_pos hr]
    field_simp
  simp_rw [heq] at hle
  rw [intervalIntegral.integral_const_mul] at hle
  calc (2*π)⁻¹* ‖∫ θ in (0:ℝ)..2*π,deriv (circleMap z r) θ•
        ((1/(circleMap z r θ-z)^2)•characteristic U (circleMap z r θ))‖
      ≤ (2*π)⁻¹*(r⁻¹*∫ θ in (0:ℝ)..2*π, ‖characteristic U (circleMap z r θ)‖):=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2*π*r)⁻¹*∫ θ in (0:ℝ)..2*π, ‖characteristic U (circleMap z r θ)‖ :=by
        rw [mul_inv];ring
lemma zQi1 (U:Matrix.unitaryGroup (Fin n) ℂ) (z:ℂ) {r:ℝ} (hr:0<r):
 ‖deriv (characteristic U) z‖ <=r⁻¹*∫ θ, ‖characteristic U (circleMap z r θ)‖ ∂nuC:=by
 rw [zQee]
 refine (zQgs U z hr).trans (le_of_eq ?_)
 rw [mul_inv];ring
lemma zQ32 (U:Matrix.unitaryGroup (Fin n) ℂ) (z:ℂ) (r:ℝ):
 Continuous fun θ=> ‖characteristic U (circleMap z r θ)‖ :=
 ((OMA.PR.zQ2h U).continuous.comp (continuous_circleMap z r)).norm
lemma zQ91 (z:ℂ) {r:ℝ} (hr:0<r) (θ:ℝ): ‖circleMap z r θ‖ <= ‖z‖ +r:=by
 have h:=norm_add_le z (circleMap 0 r θ)
 rw [norm_circleMap_zero,abs_of_pos hr] at h
 have e:z+circleMap 0 r θ=circleMap z r θ:=by
  rw [←circleMap_sub_center z r θ];ring
 rwa [e] at h
theorem zQbx (hP2:zQ88) {z:ℂ} (hz: ‖z‖ <1) (k:ℕ):
    ∃ C :ℝ,∀ (n:ℕ) (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)),IsProbabilityMeasure μ->
      μ.IsMulLeftInvariant->
      ∫⁻ U,ENNReal.ofReal (‖deriv (characteristic U) z‖ ^((2*(k+1):ℕ):ℝ)) ∂μ<=
        ENNReal.ofReal C:=by
  set r:ℝ:=(1- ‖z‖)/2 with hr
  have hr0:0<r:=by rw [hr];linarith
  set ρ:ℝ:=(1+ ‖z‖)/2 with hρ
  have hρ1:ρ<1:=by rw [hρ];linarith
  set p:ℕ:=2*(k+1) with hp
  set K:ℝ:=Real.exp ((∑ m∈Finset.range (k+2),(m:ℝ)*((k+1).choose m:ℝ)^2)*
    (1/(1-ρ)^(k+1))^2) with hK
  refine ⟨(r⁻¹)^p*K,fun n μ hμ zQ8=>?_⟩
  haveI:=hμ
  have hpt:∀ U:Matrix.unitaryGroup (Fin n) ℂ, ‖deriv (characteristic U) z‖ ^p<=
      (r⁻¹)^p*∫ θ, ‖characteristic U (circleMap z r θ)‖ ^p ∂nuC:=by
    intro U
    have h1:=zQi1 U z hr0
    have hc:=zQ32 U z r
    have hJ:=(convexOn_pow p).map_integral_le (μ:=nuC)
      (f:=fun θ=> ‖characteristic U (circleMap z r θ)‖) (continuous_pow p).continuousOn
      isClosed_Ici (Filter.Eventually.of_forall fun θ=>norm_nonneg _) (zQ3u hc)
      (zQ3u (hc.pow p))
    calc ‖deriv (characteristic U) z‖ ^p
        ≤ (r⁻¹*∫ θ, ‖characteristic U (circleMap z r θ)‖ ∂nuC)^p:=
          pow_le_pow_left₀ (norm_nonneg _) h1 p
      _=(r⁻¹)^p*(∫ θ, ‖characteristic U (circleMap z r θ)‖ ∂nuC)^p:=mul_pow _ _ _
      _ ≤ (r⁻¹)^p*∫ θ, ‖characteristic U (circleMap z r θ)‖ ^p ∂nuC:=
          mul_le_mul_of_nonneg_left hJ (pow_nonneg (inv_nonneg.mpr hr0.le) _)
  have hbd:∀ θ:ℝ,∫⁻ U,ENNReal.ofReal (‖characteristic U (circleMap z r θ)‖ ^p) ∂μ<=
      ENNReal.ofReal K:=by
    intro θ
    have hw: ‖circleMap z r θ‖ <=ρ:=by
      have:=zQ91 z hr0 θ
      linarith
    have hw1: ‖circleMap z r θ‖ <1:=lt_of_le_of_lt hw hρ1
    have h:=zQbv hP2 μ zQ8 k hw1
    simp only [Real.rpow_natCast] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun m _=>by positivity)
    have h1:0<1-ρ:=by linarith
    have h2:1-ρ<=1- ‖circleMap z r θ‖ :=by linarith
    have h3:(1-ρ)^(k+1)<=(1- ‖circleMap z r θ‖)^(k+1):=pow_le_pow_left₀ h1.le h2 _
    have h4:1/(1- ‖circleMap z r θ‖)^(k+1)<=1/(1-ρ)^(k+1):=
      one_div_le_one_div_of_le (pow_pos h1 _) h3
    exact pow_le_pow_left₀ (one_div_nonneg.mpr (pow_nonneg (by linarith) _)) h4 2
  have zQ28:Measurable (Function.uncurry fun (U:Matrix.unitaryGroup (Fin n) ℂ) (θ:ℝ)=>
      ENNReal.ofReal (‖characteristic U (circleMap z r θ)‖ ^p)):=by
    show Measurable fun q:Matrix.unitaryGroup (Fin n) ℂ×ℝ=>
      ENNReal.ofReal (‖characteristic q.1 (circleMap z r q.2)‖ ^p)
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    exact ((OMA.PR.zQ22.comp (continuous_fst.prodMk
      ((continuous_circleMap z r).comp continuous_snd))).norm.pow p)
  simp only [Real.rpow_natCast]
  calc ∫⁻ U,ENNReal.ofReal (‖deriv (characteristic U) z‖ ^p) ∂μ
      ≤ ∫⁻ U,ENNReal.ofReal ((r⁻¹)^p)*
          ∫⁻ θ,ENNReal.ofReal (‖characteristic U (circleMap z r θ)‖ ^p) ∂nuC ∂μ:=by
        refine lintegral_mono fun U=>?_
        have hi:Integrable (fun θ=> ‖characteristic U (circleMap z r θ)‖ ^p) nuC:=
          zQ3u ((zQ32 U z r).pow p)
        rw [←ofReal_integral_eq_lintegral_ofReal hi
          (Filter.Eventually.of_forall fun θ=>by positivity),
           <-ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr0.le) _)]
        exact ENNReal.ofReal_le_ofReal (hpt U)
    _ = ENNReal.ofReal ((r⁻¹)^p)*∫⁻ θ,∫⁻ U,
          ENNReal.ofReal (‖characteristic U (circleMap z r θ)‖ ^p) ∂μ ∂nuC:=by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap zQ28.aemeasurable]
    _ ≤ ENNReal.ofReal ((r⁻¹)^p)*∫⁻ _θ,ENNReal.ofReal K ∂nuC:=
        mul_le_mul_right (lintegral_mono hbd) _
    _ = ENNReal.ofReal ((r⁻¹)^p*K):=by
        rw [lintegral_const,measure_univ,mul_one,
           <-ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr0.le) _)]
end OMA.AB
end
section
open MeasureTheory Set Complex Filter
open OMA.S_arxiv_2409_03687
open scoped Real ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace Nat
namespace OMA.AB
noncomputable local instance instMSUD (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUD (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {n:ℕ}
noncomputable def bf (z:ℂ) (t:ℝ):ℂ:=
 -(Complex.exp (-(t*Complex.I))/(1-z*Complex.exp (-(t*Complex.I))))
noncomputable def gx (z ξ:ℂ) (t:ℝ):ℂ:=Complex.exp ((⟪bf z t,ξ⟫_ℝ:ℂ)*Complex.I)
lemma zQd5 {z:ℂ} (hz: ‖z‖ <1):Continuous (bf z):=by
 have he:Continuous fun t:ℝ=>Complex.exp (-(t*Complex.I)):=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)
 exact (he.div (continuous_const.sub (continuous_const.mul he)) fun t=>zQ4q hz t).neg
lemma zQ6r {z:ℂ} (hz: ‖z‖ <1) (ξ:ℂ):Continuous (gx z ξ):=
 Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
  ((zQd5 hz).inner continuous_const)).mul continuous_const)
lemma zQks (z ξ:ℂ) (t:ℝ): ‖gx z ξ t‖ =1:=Complex.norm_exp_ofReal_mul_I _
theorem zQi2 (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
 (zQ8:μ.IsMulLeftInvariant) {z:ℂ} (hz: ‖z‖ <1) (ξ:ℂ):
 charFun (μ.map fun U:Matrix.unitaryGroup (Fin n) ℂ=>OMA.SR.zQq z U.val) ξ=
  (hm (gx z ξ) n).det:=by
 have hB:=OMA.SR.zQ1d (n:=n) hz
 have hf:Continuous fun y:ℂ=>Complex.exp ((⟪y,ξ⟫_ℝ:ℂ)*Complex.I):=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
   (continuous_id.inner continuous_const)).mul continuous_const)
 rw [charFun_apply,integral_map hB.measurable.aemeasurable hf.aestronglyMeasurable]
 have hW:=OMA.Weyl.zQ4a n μ zQ8
  (fun U:Matrix.unitaryGroup (Fin n) ℂ=>Complex.exp ((⟪OMA.SR.zQq z U.val,ξ⟫_ℝ:ℂ)*Complex.I))
  (hf.comp hB) (fun g U=>by simp only [OMA.SR.zQ81])
 rw [hW]
 rw [←zQed (gx z ξ) (zQ6r hz ξ)]
 congr 1
 refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _=>measurableSet_Ioo) fun θ _=>?_
 congr 1
 simp only [OMA.SR.zQcb hz,sum_inner,Complex.ofReal_sum,Finset.sum_mul,
  Complex.exp_sum]
 rfl
lemma zQgt (g:ℝ->ℂ):hm g n=OMA.TP.toep g n:=by
 ext j k
 simp only [hm,OMA.TP.toep,OMA.TP.fc,Matrix.of_apply]
 congr 1
 refine setIntegral_congr_fun measurableSet_Ioo fun t _=>?_
 congr 2
 push_cast
 ring
def zQ89 (z:ℂ):Prop:=∃ C:ℝ,∀ ξ:ℂ,1<= ‖ξ‖ ->∀ m:ℤ,
  ‖∫ θ in Set.Ioo (-Real.pi) Real.pi,Complex.exp ((((starRingEnd ℂ)
    (1/(Complex.exp (θ*Complex.I)-z))*ξ).re:ℂ)*Complex.I)*
      Complex.exp (m*θ*Complex.I)‖ <=C*(1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2)
lemma zQn1 {z:ℂ} (hz: ‖z‖ <1) (t:ℝ):bf z t=-(1/(Complex.exp (t*Complex.I)-z)):=by
 have he:Complex.exp (-(t*Complex.I))*Complex.exp (t*Complex.I)=1:=by
  rw [←Complex.exp_add,neg_add_cancel,Complex.exp_zero]
 have h1:=zQ4q hz t
 have h2:Complex.exp (t*Complex.I)-z≠0:=by
  intro h
  have: ‖Complex.exp (t*Complex.I)‖ = ‖z‖ :=by rw [sub_eq_zero.mp h]
  rw [Complex.norm_exp_ofReal_mul_I] at this
  linarith
 unfold bf
 congr 1
 rw [div_eq_div_iff h1 h2]
 linear_combination he
lemma zQb4: ‖(2*π:ℂ)⁻¹‖ =(2*π)⁻¹:=by
 rw [norm_inv,show (2*π:ℂ)=((2*π:ℝ):ℂ) by push_cast;ring,Complex.norm_real,
  Real.norm_eq_abs,abs_of_pos (by positivity)]
lemma zQff {z:ℂ} (hz: ‖z‖ <1) (h5:zQ89 z):∃ C:ℝ,0<C∧∀ ξ:ℂ,1<= ‖ξ‖ ->
    ∀ m:ℤ, ‖OMA.TP.fc (gx z ξ) m‖ <=C*(1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2):=by
  obtain ⟨C5,hC5⟩:=h5
  refine ⟨max C5 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun ξ hξ m=>?_⟩
  have hξ':1<= ‖-ξ‖ :=by rwa [norm_neg]
  have h:=hC5 (-ξ) hξ' (-m)
  have e:OMA.TP.fc (gx z ξ) m=(2*π:ℂ)⁻¹*∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Complex.exp ((((starRingEnd ℂ) (1/(Complex.exp (θ*Complex.I)-z))*(-ξ)).re:ℂ)*
        Complex.I)*Complex.exp (((-m:ℤ):ℂ)*θ*Complex.I):=by
    unfold OMA.TP.fc
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t _=>?_
    have hin:⟪bf z t,ξ⟫_ℝ=
        (((starRingEnd ℂ) (1/(Complex.exp (t*Complex.I)-z)))*(-ξ)).re:=by
      rw [zQn1 hz t,Complex.inner,map_neg]
      congr 1
      ring
    unfold gx
    rw [hin]
    congr 1
    congr 1
    push_cast
    ring
  rw [e,norm_mul,zQb4]
  have hX:0<=(1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2):=by positivity
  have hle:(2*π)⁻¹*C5<=max C5 1:=by
    rcases le_or_gt 0 C5 with h0 | h0
    · have:(2*π)⁻¹<=1:=inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
      calc (2*π)⁻¹*C5<=1*C5:=mul_le_mul_of_nonneg_right this h0
        _<=max C5 1:=by rw [one_mul];exact le_max_left _ _
    · have:(2*π)⁻¹*C5<0:=mul_neg_of_pos_of_neg (by positivity) h0
      linarith [le_max_right C5 1]
  calc (2 *π)⁻¹* ‖∫ θ in Set.Ioo (-Real.pi) Real.pi,
        Complex.exp ((((starRingEnd ℂ) (1/(Complex.exp (θ*Complex.I)-z))*(-ξ)).re:ℂ)*
          Complex.I)*Complex.exp (((-m:ℤ):ℂ)*θ*Complex.I)‖
      ≤ (2*π)⁻¹*(C5*(1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2)):=by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [Int.cast_neg,abs_neg,norm_neg] using h
    _=((2*π)⁻¹*C5)*((1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2)):=by ring
    _<=max C5 1*((1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2)):=mul_le_mul_of_nonneg_right hle hX
    _=max C5 1*(1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2):=by ring
lemma zQfg (A:Matrix (Fin n) (Fin n) ℂ) {x:ℝ} (hx0:0<=x) (hx:∀ i j, ‖A i j‖ <=x):
    ‖A.det‖ <=(n !:ℝ)*x^n:=by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hσ : ∀ σ:Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ•∏ i,A (σ i) i‖ <=x^n:=by
    intro σ
    have hp : ‖∏ i,A (σ i) i‖ <=x^n:=by
      rw [norm_prod]
      calc ∏ i, ‖A (σ i) i‖ <=∏ _i:Fin n,x:=
            Finset.prod_le_prod (fun i _=>norm_nonneg _) fun i _=>hx _ _
        _=x^n:=by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h,one_smul];exact hp
    · rw [h,Units.neg_smul,one_smul,norm_neg];exact hp
  calc ∑ σ:Equiv.Perm (Fin n), ‖Equiv.Perm.sign σ•∏ i,A (σ i) i‖
       <=∑ _σ:Equiv.Perm (Fin n),x^n:=Finset.sum_le_sum fun σ _=>hσ σ
    _ = (n !:ℝ)*x^n:=by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
theorem zQb5 {z:ℂ} (C:ℝ) (hC0:0<C)
 (hC:∀ ξ:ℂ,1<= ‖ξ‖ ->∀ m:ℤ, ‖OMA.TP.fc (gx z ξ) m‖ <=C*(1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2))
 (ξ:ℂ) (hξ:1<= ‖ξ‖):
 ‖(OMA.TP.toep (gx z ξ) n).det‖ <=(n !:ℝ)*(C*(1+n)* ‖ξ‖ ^(-(1:ℝ)/2))^n:=by
 have h2:0<= ‖ξ‖ ^(-(1:ℝ)/2):=by positivity
 refine zQfg _ (mul_nonneg (mul_nonneg hC0.le (by positivity)) h2) fun j k=>?_
 refine (hC ξ hξ _).trans ?_
 have h1: |((((k:ℕ):ℤ)-((j:ℕ):ℤ):ℤ):ℝ)| <=n:=by
  have hj:=j.isLt
  have hk:=k.isLt
  rw [abs_le]
  constructor<;>push_cast<;>linarith [(Nat.cast_le (α:=ℝ)).mpr hj.le,(Nat.cast_le (α:=ℝ)).mpr hk.le,
   (Nat.cast_nonneg (α:=ℝ) (j:ℕ)),(Nat.cast_nonneg (α:=ℝ) (k:ℕ))]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC0.le) h2
theorem zQa7 {z:ℂ} (hz: ‖z‖ <1) (C:ℝ) (hC0:0<C)
    (hC:∀ ξ:ℂ,1<= ‖ξ‖ ->∀ m:ℤ, ‖OMA.TP.fc (gx z ξ) m‖ <=C*(1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2))
    (ξ:ℂ) (hξ1:1<= ‖ξ‖) (hξ:4*C^2<= ‖ξ‖):
    ‖(OMA.TP.toep (gx z ξ) n).det‖ <=
      Real.exp (-((min ⌊(‖ξ‖ /(4*C^2))^(1/3:ℝ)⌋₊ n:ℕ):ℝ)/8):=by
  set x:ℝ:= ‖ξ‖ /(4*C^2) with hx
  have hC2:0<4*C^2:=by positivity
  have hx1:1<=x:=by rw [hx,le_div_iff₀ hC2];linarith
  have hx0:0<=x:=by linarith
  set M:ℕ:=⌊x^(1/3:ℝ)⌋₊ with hM
  have hM1:1<=M:=by
    rw [hM,Nat.one_le_floor_iff]
    exact Real.one_le_rpow hx1 (by norm_num)
  have hM3:(M:ℝ)^3<=x:=by
    have h1:(M:ℝ)<=x^(1/3:ℝ):=Nat.floor_le (Real.rpow_nonneg hx0 _)
    calc (M:ℝ)^3<=(x^(1/3:ℝ))^3:=pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
      _ =x:=by
        rw [←Real.rpow_natCast,<-Real.rpow_mul hx0]
        norm_num
  have hnξ:0< ‖ξ‖ :=by linarith
  have hsum :∑ m∈Finset.Ioo (-(M:ℤ)) M, ‖OMA.TP.fc (gx z ξ) m‖ ^2<=1/2:=by
    have zQ5o:∀ m∈Finset.Ioo (-(M:ℤ)) M,
        ‖OMA.TP.fc (gx z ξ) m‖ ^2<=C^2*(M:ℝ)^2* ‖ξ‖⁻¹:=by
      intro m hm
      rw [Finset.mem_Ioo] at hm
      have hm1:1+ |(m:ℝ)| <=M:=by
        have h1:-(M:ℤ)+1<=m:=by omega
        have h2:m<=(M:ℤ)-1:=by omega
        have h1':-(M:ℝ)+1<=(m:ℝ):=by exact_mod_cast h1
        have h2':(m:ℝ)<=(M:ℝ)-1:=by exact_mod_cast h2
        have: |(m:ℝ)| <=(M:ℝ)-1:=abs_le.mpr ⟨by linarith,by linarith⟩
        linarith
      have hb:=hC ξ hξ1 m
      have zQo7:(‖ξ‖ ^(-(1:ℝ)/2))^2= ‖ξ‖⁻¹:=by
        rw [←Real.rpow_natCast,<-Real.rpow_mul (norm_nonneg _)]
        norm_num [Real.rpow_neg_one]
      calc ‖OMA.TP.fc (gx z ξ) m‖ ^2<=(C*(1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2))^2:=
            pow_le_pow_left₀ (norm_nonneg _) hb 2
        _=C^2*(1+ |(m:ℝ)|)^2* ‖ξ‖⁻¹:=by rw [mul_pow,mul_pow,zQo7]
        _ ≤ C^2*(M:ℝ)^2* ‖ξ‖⁻¹:=by
            have:(1+ |(m:ℝ)|)^2<=(M:ℝ)^2:=pow_le_pow_left₀ (by positivity) hm1 2
            have hi:0<= ‖ξ‖⁻¹:=inv_nonneg.mpr (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hi
    have zQjz:((Finset.Ioo (-(M:ℤ)) M).card:ℝ)<=2*M:=by
      rw [Int.card_Ioo]
      have:((M:ℤ)- -(M:ℤ)-1).toNat<=2*M:=by omega
      exact_mod_cast this
    calc ∑ m∈Finset.Ioo (-(M:ℤ)) M, ‖OMA.TP.fc (gx z ξ) m‖ ^2
         <=∑ _m∈Finset.Ioo (-(M:ℤ)) M,C^2*(M:ℝ)^2* ‖ξ‖⁻¹:=Finset.sum_le_sum zQ5o
      _ = ((Finset.Ioo (-(M:ℤ)) M).card:ℝ)*(C^2*(M:ℝ)^2* ‖ξ‖⁻¹):=by
          rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (2*M)*(C^2*(M:ℝ)^2* ‖ξ‖⁻¹):=
          mul_le_mul_of_nonneg_right zQjz (by positivity)
      _=2*C^2*(M:ℝ)^3* ‖ξ‖⁻¹:=by ring
      _ ≤ 2*C^2*x* ‖ξ‖⁻¹:=by
          have hi:0<= ‖ξ‖⁻¹:=inv_nonneg.mpr (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM3 (by positivity)) hi
      _ = 1/2:=by
          have hC':C≠0:=hC0.ne'
          have hn': ‖ξ‖ ≠0:=hnξ.ne'
          rw [hx]
          first | (field_simp;ring) | field_simp
  have hT:=OMA.TP.zQ90 (n:=n) (zQ6r hz ξ) (zQks z ξ) M hM1 hsum
  have he:Real.exp (-((min M n:ℕ):ℝ)/4)=Real.exp (-((min M n:ℕ):ℝ)/8)^2:=by
    rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  rw [he] at hT
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp hT
end OMA.AB
end
section
open MeasureTheory Set
open scoped Real ENNReal
namespace OMA.RAD
lemma zQ57 (F:ℝ->ℝ≥0∞) (hF:Measurable F):
    ∫⁻ ξ:ℂ,F ‖ξ‖ =ENNReal.ofReal (2*π)*∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal r*F r:=by
  rw [←Complex.lintegral_comp_polarCoord_symm,polarCoord_target]
  have hS:MeasurableSet (Ioi (0:ℝ)×ˢ Ioo (-π) π):=measurableSet_Ioi.prod measurableSet_Ioo
  rw [setLIntegral_congr_fun hS (g:=fun p:ℝ×ℝ=>ENNReal.ofReal p.1*F p.1) (fun p hp=>by
    simp only [smul_eq_mul,Complex.norm_polarCoord_symm,
      abs_of_pos (show (0:ℝ)<p.1 from hp.1)])]
  have hm:AEMeasurable (fun x:ℝ×ℝ=>ENNReal.ofReal x.1*F x.1)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π))):=
    ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hF.comp measurable_fst)).aemeasurable
  rw [show (volume:Measure (ℝ×ℝ))=(volume:Measure ℝ).prod volume from rfl,
     <-Measure.prod_restrict,lintegral_prod _ hm]
  simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    mul_comm (∫⁻ x in Ioi (0:ℝ),ENNReal.ofReal x*F x)]
  congr 2
  ring
lemma zQ5l {r a:ℝ} (hr:0<r):
 ENNReal.ofReal r*ENNReal.ofReal (r^a)=ENNReal.ofReal (r^(a+1)):=by
 rw [←ENNReal.ofReal_mul hr.le,Real.rpow_add hr,Real.rpow_one,mul_comm]
lemma zQef {a R:ℝ} (ha:-2<a) (hR:0<R):
    ∫⁻ ξ:ℂ,(if ‖ξ‖ <R then ENNReal.ofReal (‖ξ‖ ^a) else 0)=
      ENNReal.ofReal (2*π*(R^(a+2)/(a+2))):=by
  have hF:Measurable fun r:ℝ=>if r<R then ENNReal.ofReal (r^a) else 0:=
    Measurable.ite measurableSet_Iio (ENNReal.measurable_ofReal.comp (measurable_id.pow_const a))
      measurable_const
  rw [zQ57 _ hF,ENNReal.ofReal_mul (show (0:ℝ)<=2*π by positivity)]
  congr 1
  have h1:∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal r*(if r<R then ENNReal.ofReal (r^a) else 0)=
      ∫⁻ r in Ioi (0:ℝ),(Iio R).indicator (fun r=>ENNReal.ofReal (r^(a+1))) r:=by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr:0<r)=>?_
    by_cases h:r<R
    · rw [if_pos h,indicator_of_mem (show r∈Iio R from h),zQ5l hr]
    · rw [if_neg h,indicator_of_notMem (show r∉Iio R from h),mul_zero]
  rw [h1,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    Set.Iio_inter_Ioi]
  have hint:IntegrableOn (fun r:ℝ=>r^(a+1)) (Ioo 0 R):=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioo).mpr
    (Filter.Eventually.of_forall fun r hr=>Real.rpow_nonneg hr.1.le _))]
  congr 1
  rw [←integral_Ioc_eq_integral_Ioo,<-intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith)),Real.zero_rpow (ne_of_gt (by linarith)),
    show a+1+1=a+2 by ring,sub_zero]
lemma zQeg {a R:ℝ} (ha:a< -2) (hR:0<R):
    ∫⁻ ξ:ℂ,(if R<= ‖ξ‖ then ENNReal.ofReal (‖ξ‖ ^a) else 0)=
      ENNReal.ofReal (2*π*(R^(a+2)/(-(a+2)))):=by
  have hF:Measurable fun r:ℝ=>if R<=r then ENNReal.ofReal (r^a) else 0:=
    Measurable.ite measurableSet_Ici (ENNReal.measurable_ofReal.comp (measurable_id.pow_const a))
      measurable_const
  rw [zQ57 _ hF,ENNReal.ofReal_mul (show (0:ℝ)<=2*π by positivity)]
  congr 1
  have h1:∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal r*(if R<=r then ENNReal.ofReal (r^a) else 0)=
      ∫⁻ r in Ioi (0:ℝ),(Ici R).indicator (fun r=>ENNReal.ofReal (r^(a+1))) r:=by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr:0<r)=>?_
    by_cases h:R<=r
    · rw [if_pos h,indicator_of_mem (show r∈Ici R from h),zQ5l hr]
    · rw [if_neg h,indicator_of_notMem (show r∉Ici R from h),mul_zero]
  rw [h1,lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    show Ici R∩Ioi (0:ℝ)=Ici R from inter_eq_left.mpr fun r hr=>lt_of_lt_of_le hR hr,
    setLIntegral_congr Ioi_ae_eq_Ici.symm]
  have hint:IntegrableOn (fun r:ℝ=>r^(a+1)) (Ioi R):=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR
  rw [←ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Filter.Eventually.of_forall fun r (hr:R<r)=>Real.rpow_nonneg (hR.trans hr).le _)),
    integral_Ioi_rpow_of_lt (by linarith) hR]
  congr 1
  rw [show a+1+1=a+2 by ring,div_neg,neg_div]
end OMA.RAD
end
section
open MeasureTheory Set Complex Filter
open OMA.S_arxiv_2409_03687
open scoped Real ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace Nat
namespace OMA.AB
noncomputable local instance instMSUE (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUE (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
lemma zQ92 {x:ℝ} (hx:1<=x):
    Real.exp (-(⌊x^(1/3:ℝ)⌋₊:ℝ)/8)<=Real.exp (1/8)*(720*8^6)*(x^2)⁻¹:=by
  have hx0:0<x:=by linarith
  set y:ℝ:=x^(1/3:ℝ) with hy
  have hy1:1<=y:=Real.one_le_rpow hx (by norm_num)
  have hy6:y^6=x^2:=by
    rw [hy,<-Real.rpow_natCast,<-Real.rpow_natCast,<-Real.rpow_mul hx0.le]
    norm_num
  have hfl:y-1<(⌊y⌋₊:ℝ):=by have:=Nat.lt_floor_add_one y;linarith
  have h1:Real.exp (-(⌊y⌋₊:ℝ)/8)<=Real.exp (1/8)*Real.exp (-(y/8)):=by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp:=Real.pow_div_factorial_le_exp (y/8) (by linarith) 6
  have hpos:0<(y/8)^6/(6 !:ℝ):=by
    have:0<y/8:=by linarith
    positivity
  have h2:Real.exp (-(y/8))<=720*8^6*(x^2)⁻¹:=by
    rw [Real.exp_neg]
    refine (inv_anti₀ hpos hp).trans (le_of_eq ?_)
    rw [←hy6]
    have hy0:y≠0:=by linarith
    rw [Nat.factorial]
    norm_num [Nat.factorial]
    field_simp
    ring
  calc Real.exp (-(⌊y⌋₊:ℝ)/8)<=Real.exp (1/8)*Real.exp (-(y/8)):=h1
    _ ≤ Real.exp (1/8)*(720*8^6*(x^2)⁻¹):=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _=Real.exp (1/8)*(720*8^6)*(x^2)⁻¹:=by ring
lemma zQby (n:ℕ):
    Real.exp (-(n:ℝ)/8)*((n:ℝ)+1)^16<=8^16*(16 !:ℝ)*Real.exp (1/8):=by
  have hp:=Real.pow_div_factorial_le_exp (((n:ℝ)+1)/8) (by positivity) 16
  have hf:(0:ℝ)<(16 !:ℝ):=by positivity
  have h1:((n:ℝ)+1)^16<=8^16*(16 !:ℝ)*Real.exp (((n:ℝ)+1)/8):=by
    rw [div_pow,div_div,div_le_iff₀ (by positivity)] at hp
    linarith
  have he:Real.exp (((n:ℝ)+1)/8)=Real.exp ((n:ℝ)/8)*Real.exp (1/8):=by
    rw [←Real.exp_add];congr 1;ring
  rw [he] at h1
  have h2:Real.exp (-(n:ℝ)/8)*Real.exp ((n:ℝ)/8)=1:=by
    rw [←Real.exp_add];simp [neg_div]
  calc Real.exp (-(n:ℝ)/8)*((n:ℝ)+1)^16
      ≤ Real.exp (-(n:ℝ)/8)*(8^16*(16 !:ℝ)*(Real.exp ((n:ℝ)/8)*Real.exp (1/8))):=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (Real.exp (-(n:ℝ)/8)*Real.exp ((n:ℝ)/8))*(8^16*(16 !:ℝ)*Real.exp (1/8)):=by
        ring
    _=8^16*(16 !:ℝ)*Real.exp (1/8):=by rw [h2,one_mul]
lemma zQd6 {C b:ℝ} (hC0:0<C) (hb2:b<2) {n:ℕ} (hn16:16<=n) (hnC:C<=n):
    (n !:ℝ)*(C*(1+n))^n*(((n:ℝ)+1)^8)^(b-n/2)<=1:=by
  set B:ℝ:=(n:ℝ)+1 with hB
  have hB1:1<=B:=by rw [hB];linarith [(Nat.cast_nonneg n:(0:ℝ)<=n)]
  have hB0:0<B:=by linarith
  have hfac:(n !:ℝ)<=B^n:=by
    have h1:(n !:ℝ)<=(n:ℝ)^n:=by exact_mod_cast Nat.factorial_le_pow n
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by rw [hB];linarith) n)
  have hCB:(C*(1+n))^n<=(B*B)^n:=by
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [hB,add_comm 1 (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hT:(B^8)^(b-n/2)<=B^((16:ℝ)-4*n):=by
    rw [←Real.rpow_natCast,<-Real.rpow_mul hB0.le]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by push_cast;nlinarith)
  have zQ1w:(n !:ℝ)*(C*(1+n))^n*(B^8)^(b-n/2)<=
      B^n*(B*B)^n*B^((16:ℝ)-4*n):=by
    gcongr
  have hfin:B^n*(B*B)^n*B^((16:ℝ)-4*n)=B^((16:ℝ)-n):=by
    rw [mul_pow,<-pow_add,<-pow_add,<-Real.rpow_natCast,<-Real.rpow_add hB0]
    congr 1
    push_cast
    ring
  have hle1:B^((16:ℝ)-n)<=1:=
    Real.rpow_le_one_of_one_le_of_nonpos hB1 (by
      have:(16:ℝ)<=n:=by exact_mod_cast hn16
      linarith)
  calc (n !:ℝ)*(C*(1+n))^n*(((n:ℝ)+1)^8)^(b-n/2)
      =(n !:ℝ)*(C*(1+n))^n*(B^8)^(b-n/2):=by rw [hB]
    _<=B^n*(B*B)^n*B^((16:ℝ)-4*n):=zQ1w
    _=B^((16:ℝ)-n):=hfin
    _<=1:=hle1
theorem zQeh {z:ℂ} (hz: ‖z‖ <1) (h5:zQ89 z) {b:ℝ} (hb0:0<b) (hb2:b<2):
    ∃ Cf:ℝ,∃ N0:ℕ,∀ n≥N0,∀ μ:Measure (Matrix.unitaryGroup (Fin n) ℂ),
      IsProbabilityMeasure μ->μ.IsMulLeftInvariant->
      ∫⁻ U,ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-b)) ∂μ<=ENNReal.ofReal Cf:=by
  obtain ⟨C,hC0,hC⟩:=zQff hz h5
  obtain ⟨C4,hC4⟩:=OMA.NM.zQd2 b hb0 hb2
  set R0:ℝ:=max 1 (4*C^2) with hR0
  have hR01:1<=R0:=le_max_left _ _
  have zQ8c:0<R0:=by linarith
  set D:ℝ:=Real.exp (1/8)*(720*8^6)*(4*C^2)^2 with hD
  have hD0:0<=D:=by rw [hD];positivity
  set I1:ℝ:=2*π*(R0^(b-2+2)/(b-2+2)) with hI1
  set I2:ℝ:=2*π*(R0^(b-4+2)/(-(b-4+2))) with hI2
  set K3:ℝ:=8^16*(16 !:ℝ)*Real.exp (1/8) with hK3
  set J:ℝ:=I1+D*I2+K3*(2*π*(1/b))+2*π with hJ
  refine ⟨max C4 0*(1+J),max 16 ⌈C⌉₊,fun n hn μ hμ zQ8=>?_⟩
  haveI:=hμ
  have hn16:16<=n:=le_trans (le_max_left _ _) hn
  have hnC:C<=n:=(Nat.le_ceil C).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hnR:(16:ℝ)<=n:=by exact_mod_cast hn16
  have hB:=OMA.SR.zQ1d (n:=n) hz
  set ν:Measure ℂ:=μ.map fun U:Matrix.unitaryGroup (Fin n) ℂ=>OMA.SR.zQq z U.val with hν
  haveI:IsProbabilityMeasure ν:=Measure.isProbabilityMeasure_map hB.measurable.aemeasurable
  have hφ:∀ ξ:ℂ,charFun ν ξ=(OMA.TP.toep (gx z ξ) n).det:=fun ξ=>by
    rw [hν,zQi2 μ zQ8 hz ξ,zQgt]
  set T:ℝ:=((n:ℝ)+1)^8 with hT
  have hT0:0<T:=by rw [hT];positivity
  have hT1:1<=T:=by rw [hT];exact one_le_pow₀ (by linarith [(Nat.cast_nonneg n:(0:ℝ)<=n)])
  set L:ℝ:=(n !:ℝ)*(C*(1+n))^n with hL
  have hL0:0<=L:=by
    rw [hL];exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg hC0.le (by positivity)) _)
  have hfar:∀ ξ:ℂ,R0<= ‖ξ‖ ->
      ‖charFun ν ξ‖ <=D*(‖ξ‖ ^2)⁻¹+Real.exp (-(n:ℝ)/8):=by
    intro ξ hξ
    have hξ1:1<= ‖ξ‖ :=hR01.trans hξ
    have hξ4:4*C^2<= ‖ξ‖ :=(le_max_right _ _).trans hξ
    rw [hφ]
    refine (zQa7 hz C hC0 hC ξ hξ1 hξ4).trans ?_
    have hx1:1<= ‖ξ‖ /(4*C^2):=by rw [le_div_iff₀ (by positivity)];linarith
    have hE:=zQ92 hx1
    have hx2:((‖ξ‖ /(4*C^2))^2)⁻¹=(4*C^2)^2*(‖ξ‖ ^2)⁻¹:=by
      rw [div_pow,inv_div,div_eq_mul_inv]
    rw [hx2] at hE
    rcases le_total ⌊(‖ξ‖ /(4*C^2))^(1/3:ℝ)⌋₊ n with h | h
    · rw [min_eq_left h]
      have h0:0<=Real.exp (-(n:ℝ)/8):=(Real.exp_pos _).le
      calc Real.exp (-((⌊(‖ξ‖ /(4*C^2))^(1/3:ℝ)⌋₊:ℕ):ℝ)/8)
           <=Real.exp (1/8)*(720*8^6)*((4*C^2)^2*(‖ξ‖ ^2)⁻¹):=hE
        _=D*(‖ξ‖ ^2)⁻¹:=by rw [hD];ring
        _<=D*(‖ξ‖ ^2)⁻¹+Real.exp (-(n:ℝ)/8):=le_add_of_nonneg_right h0
    · rw [min_eq_right h]
      have h0:0<=D*(‖ξ‖ ^2)⁻¹:=mul_nonneg hD0 (by positivity)
      linarith
  have zQo8:∀ ξ:ℂ,1<= ‖ξ‖ -> ‖charFun ν ξ‖ <=L* ‖ξ‖ ^(-(n:ℝ)/2):=by
    intro ξ hξ
    rw [hφ]
    refine (zQb5 C hC0 hC ξ hξ).trans (le_of_eq ?_)
    rw [hL,mul_pow,<-mul_assoc,<-Real.rpow_natCast (‖ξ‖ ^(-(1:ℝ)/2)),
       <-Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  have hpw :∀ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (‖ξ‖ ^(b-2))<=
      (if ‖ξ‖ <R0 then ENNReal.ofReal (‖ξ‖ ^(b-2)) else 0)+
      ENNReal.ofReal D*(if R0<= ‖ξ‖ then ENNReal.ofReal (‖ξ‖ ^(b-4)) else 0)+
      ENNReal.ofReal (Real.exp (-(n:ℝ)/8))*
        (if ‖ξ‖ <T then ENNReal.ofReal (‖ξ‖ ^(b-2)) else 0)+
      ENNReal.ofReal L*(if T<= ‖ξ‖ then ENNReal.ofReal (‖ξ‖ ^(b-2-n/2)) else 0):=by
    intro ξ
    rw [←ofReal_norm]
    by_cases h1: ‖ξ‖ <R0
    · rw [if_pos h1]
      have:ENNReal.ofReal ‖charFun ν ξ‖ *ENNReal.ofReal (‖ξ‖ ^(b-2))<=
          ENNReal.ofReal (‖ξ‖ ^(b-2)):=by
        rw [←ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
          (norm_charFun_le_one ξ))
      refine this.trans ?_
      refine le_trans ?_ le_self_add
      refine le_trans ?_ le_self_add
      exact le_self_add
    · have hR :R0<= ‖ξ‖ :=le_of_not_gt h1
      have hξ0:0< ‖ξ‖ :=lt_of_lt_of_le zQ8c hR
      have hξ1:1<= ‖ξ‖ :=hR01.trans hR
      have zQo9:(‖ξ‖ ^2)⁻¹* ‖ξ‖ ^(b-2)= ‖ξ‖ ^(b-4):=by
        rw [←Real.rpow_natCast,<-Real.rpow_neg (norm_nonneg _),<-Real.rpow_add hξ0]
        congr 1;push_cast;ring
      rw [if_neg h1,if_pos hR,zero_add]
      by_cases h2: ‖ξ‖ <T
      · rw [if_pos h2,if_neg (not_le.mpr h2),mul_zero,add_zero]
        have hb:=hfar ξ hR
        rw [←ENNReal.ofReal_mul (norm_nonneg _),<-ENNReal.ofReal_mul hD0,
           <-ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (mul_nonneg hD0 (Real.rpow_nonneg (norm_nonneg _) _))
            (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖charFun ν ξ‖ * ‖ξ‖ ^(b-2)
            ≤ (D*(‖ξ‖ ^2)⁻¹+Real.exp (-(n:ℝ)/8))* ‖ξ‖ ^(b-2):=
              mul_le_mul_of_nonneg_right hb (by positivity)
          _=D*((‖ξ‖ ^2)⁻¹* ‖ξ‖ ^(b-2))+Real.exp (-(n:ℝ)/8)* ‖ξ‖ ^(b-2):=by ring
          _=D* ‖ξ‖ ^(b-4)+Real.exp (-(n:ℝ)/8)* ‖ξ‖ ^(b-2):=by rw [zQo9]
      · rw [if_neg h2,if_pos (le_of_not_gt h2),mul_zero,add_zero]
        have hb:=zQo8 ξ hξ1
        have zQoa: ‖ξ‖ ^(-(n:ℝ)/2)* ‖ξ‖ ^(b-2)= ‖ξ‖ ^(b-2-n/2):=by
          rw [←Real.rpow_add hξ0];congr 1;ring
        refine le_trans ?_ le_add_self
        rw [←ENNReal.ofReal_mul (norm_nonneg _),<-ENNReal.ofReal_mul hL0]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖charFun ν ξ‖ * ‖ξ‖ ^(b-2)<=(L* ‖ξ‖ ^(-(n:ℝ)/2))* ‖ξ‖ ^(b-2):=
              mul_le_mul_of_nonneg_right hb (by positivity)
          _=L* ‖ξ‖ ^(b-2-n/2):=by rw [mul_assoc,zQoa]
  have hm1:∀ (R a:ℝ),Measurable fun ξ:ℂ=>if ‖ξ‖ <R then ENNReal.ofReal (‖ξ‖ ^a) else 0:=
    fun R a=>Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const a)) measurable_const
  have hm2:∀ (R a:ℝ),Measurable fun ξ:ℂ=>if R<= ‖ξ‖ then ENNReal.ofReal (‖ξ‖ ^a) else 0:=
    fun R a=>Measurable.ite (measurableSet_le measurable_const measurable_norm)
      (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const a)) measurable_const
  have hI1n:0<=I1:=by
    rw [hI1]
    exact mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg zQ8c.le _) (by linarith))
  have hI2n:0<=D*I2:=by
    rw [hI2]
    exact mul_nonneg hD0 (mul_nonneg (by positivity)
      (div_nonneg (Real.rpow_nonneg zQ8c.le _) (by linarith)))
  have hKn:0<=K3*(2*π*(1/b)):=by rw [hK3];positivity
  have h2π:(0:ℝ)<=2*π:=by positivity
  have hJ0:0<=J:=by rw [hJ];linarith
  have hint :∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (‖ξ‖ ^(b-2))<=ENNReal.ofReal J:=by
    refine (lintegral_mono hpw).trans ?_
    rw [lintegral_add_right _ ((hm2 T _).const_mul _),lintegral_add_right _ ((hm1 T _).const_mul _),
      lintegral_add_right _ ((hm2 R0 _).const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      OMA.RAD.zQef (a:=b-2) (by linarith) zQ8c,
      OMA.RAD.zQeg (a:=b-4) (by linarith) zQ8c,
      OMA.RAD.zQef (a:=b-2) (by linarith) hT0,
      OMA.RAD.zQeg (a:=b-2-n/2) (by linarith) hT0]
    have t2:ENNReal.ofReal D*ENNReal.ofReal (2*π*(R0^(b-4+2)/(-(b-4+2))))<=
        ENNReal.ofReal (D*I2):=by rw [ENNReal.ofReal_mul hD0]
    have t3 :ENNReal.ofReal (Real.exp (-(n:ℝ)/8))*
        ENNReal.ofReal (2*π*(T^(b-2+2)/(b-2+2)))<=
        ENNReal.ofReal (K3*(2*π*(1/b))):=by
      rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show b-2+2=b by ring]
      have hTb:T^b<=((n:ℝ)+1)^16:=by
        calc T^b<=T^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le hT1 hb2.le
          _=((n:ℝ)+1)^16:=by rw [hT,Real.rpow_two,<-pow_mul]
      have hE:=zQby n
      have hpb:0<=2*π*(1/b):=by positivity
      calc Real.exp (-(n:ℝ)/8)*(2*π*(T^b/b))
          =(Real.exp (-(n:ℝ)/8)*T^b)*(2*π*(1/b)):=by ring
        _ ≤ (Real.exp (-(n:ℝ)/8)*((n:ℝ)+1)^16)*(2*π*(1/b)):=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTb (Real.exp_pos _).le) hpb
        _<=K3*(2*π*(1/b)):=mul_le_mul_of_nonneg_right (by rw [hK3];exact hE) hpb
    have t4 :ENNReal.ofReal L*ENNReal.ofReal (2*π*(T^(b-2-n/2+2)/
        (-(b-2-n/2+2))))<=ENNReal.ofReal (2*π):=by
      rw [←ENNReal.ofReal_mul hL0]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show b-2-(n:ℝ)/2+2=b-n/2 by ring]
      have hls:L*T^(b-n/2)<=1:=zQd6 hC0 hb2 hn16 hnC
      have hden:1<=-(b-n/2):=by linarith
      calc L*(2*π*(T^(b-n/2)/ -(b-n/2)))
          =2*π*((L*T^(b-n/2))/ -(b-n/2)):=by ring
        _ ≤ 2*π*1:=
            mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (hls.trans hden) (by linarith)) h2π
        _=2*π:=mul_one _
    calc ENNReal.ofReal (2*π*(R0^(b-2+2)/(b-2+2)))+
          ENNReal.ofReal D*ENNReal.ofReal (2*π*(R0^(b-4+2)/(-(b-4+2))))+
          ENNReal.ofReal (Real.exp (-(n:ℝ)/8))*
            ENNReal.ofReal (2*π*(T^(b-2+2)/(b-2+2)))+
          ENNReal.ofReal L*ENNReal.ofReal (2*π*(T^(b-2-n/2+2)/
            (-(b-2-n/2+2))))
         <=ENNReal.ofReal I1+ENNReal.ofReal (D*I2)+ENNReal.ofReal (K3*(2*π*(1/b)))+
            ENNReal.ofReal (2*π):=add_le_add (add_le_add (add_le_add le_rfl t2) t3) t4
      _ = ENNReal.ofReal J:=by
          rw [←ENNReal.ofReal_add hI1n hI2n,<-ENNReal.ofReal_add (add_nonneg hI1n hI2n) hKn,
             <-ENNReal.ofReal_add (add_nonneg (add_nonneg hI1n hI2n) hKn) h2π]
  have hP4:=hC4 ν inferInstance
  have hlm:∫⁻ U,ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-b)) ∂μ=
      ∫⁻ y,ENNReal.ofReal (‖y‖ ^(-b)) ∂ν:=by
    rw [hν,lintegral_map (Measurable.ennreal_ofReal (measurable_norm.pow_const _)) hB.measurable]
  rw [hlm]
  refine hP4.trans ?_
  calc ENNReal.ofReal C4*(1+∫⁻ ξ:ℂ, ‖charFun ν ξ‖ₑ*ENNReal.ofReal (‖ξ‖ ^(b-2)))
      ≤ ENNReal.ofReal (max C4 0)*(1+ENNReal.ofReal J):=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (add_le_add_right hint 1)
    _ = ENNReal.ofReal (max C4 0*(1+J)):=by
        rw [ENNReal.ofReal_mul (le_max_right _ _),ENNReal.ofReal_add zero_le_one hJ0,
          ENNReal.ofReal_one]
end OMA.AB
end
section
open MeasureTheory Set Complex Filter
open OMA.S_arxiv_2409_03687
open scoped Real ComplexConjugate ENNReal Nat
namespace OMA.AB
noncomputable local instance instMSUF (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUF (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
variable {n:ℕ}
lemma zQ72 {a s t:ℝ} (ha:0<=a) (hs:0<=s) (hst:s<=t):
    a^(-s)<=1+a^(-t):=by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    have h1:(0:ℝ)^(-s)<=1:=Real.zero_rpow_le_one _
    have h2:0<=(0:ℝ)^(-t):=Real.rpow_nonneg le_rfl _
    linarith
  · rcases le_or_gt 1 a with h1 | h1
    · have:a^(-s)<=1:=Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
      have h2:0<=a^(-t):=Real.rpow_nonneg ha _
      linarith
    · have:a^(-s)<=a^(-t):=Real.rpow_le_rpow_of_exponent_ge h h1.le (by linarith)
      linarith
lemma zQb6 {a s t:ℝ} (ha:0<=a) (hs:0<=s) (hst:s<=t):a^s<=1+a^t:=by
 rcases le_or_gt 1 a with h1 | h1
 · have:a^s<=a^t:=Real.rpow_le_rpow_of_exponent_le h1 hst
   linarith
 · have:a^s<=1:=Real.rpow_le_one ha h1.le hs
   have h2:0<=a^t:=Real.rpow_nonneg ha _
   linarith
lemma zQa8 {z:ℂ} (hz: ‖z‖ <1) (θ:Fin n->ℝ):
 characteristic (OMA.WeylU.zQd θ) z=Complex.exp (OMA.SR.Aser z (OMA.WeylU.zQd θ).val):=by
 rw [OMA.SR.zQca hz,Complex.exp_sum,OMA.SR.zQ2g]
 exact Finset.prod_congr rfl fun j _=>(Complex.exp_log (zQ4q hz (θ j))).symm
lemma zQ93 {z:ℂ} (hz: ‖z‖ <1) (θ:Fin n->ℝ) (q:ℝ):
 ‖deriv (characteristic (OMA.WeylU.zQd θ)) z‖ ^(-q)=
      ‖characteristic (OMA.WeylU.zQd θ) z‖ ^(-q)* ‖OMA.SR.zQq z (OMA.WeylU.zQd θ).val‖ ^(-q):=by
 rw [OMA.SR.zQ5i hz θ,<-zQa8 hz θ,norm_mul,
  Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
lemma zQd7 (μ:Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ]
    (zQ8:μ.IsMulLeftInvariant) {z:ℂ} (hz: ‖z‖ <1) (q:ℝ):
    ∫⁻ U,ENNReal.ofReal (‖deriv (characteristic U) z‖ ^(-q)) ∂μ=
      ∫⁻ U,ENNReal.ofReal (‖characteristic U z‖ ^(-q))*
        ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-q)) ∂μ:=by
  have hm1:Measurable fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      ENNReal.ofReal (‖deriv (characteristic U) z‖ ^(-q)):=
    Measurable.ennreal_ofReal ((OMA.PR.zQs z).norm.measurable.pow_const _)
  have hm2:Measurable fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      ENNReal.ofReal (‖characteristic U z‖ ^(-q))*ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-q)):=
    (Measurable.ennreal_ofReal ((zQ2r z).norm.measurable.pow_const _)).mul
      (Measurable.ennreal_ofReal ((OMA.SR.zQ1d hz).norm.measurable.pow_const _))
  rw [OMA.Weyl.zQ3s n μ zQ8 _ hm1 (fun g U=>by simp only [OMA.PR.zQ5k]),
    OMA.Weyl.zQ3s n μ zQ8 _ hm2
      (fun g U=>by simp only [OMA.PR.zQ5k,OMA.SR.zQ81])]
  congr 1
  refine lintegral_congr fun θ=>?_
  congr 1
  show ENNReal.ofReal (‖deriv (characteristic (OMA.WeylU.zQd θ)) z‖ ^(-q))=
    ENNReal.ofReal (‖characteristic (OMA.WeylU.zQd θ) z‖ ^(-q))*
      ENNReal.ofReal (‖OMA.SR.zQq z (OMA.WeylU.zQd θ).val‖ ^(-q))
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),zQ93 hz θ q]
theorem zQbz (hP2:zQ88) {z:ℂ} (hz: ‖z‖ <1) (h5:zQ89 z) {q:ℝ} (hq0:0<q)
    (hq2:q<2):
    ∃ C:ℝ,∃ N0:ℕ,∀ n≥N0,∀ μ:Measure (Matrix.unitaryGroup (Fin n) ℂ),
      IsProbabilityMeasure μ->μ.IsMulLeftInvariant->
      ∫⁻ U,ENNReal.ofReal (‖deriv (characteristic U) z‖ ^(-q)) ∂μ<=ENNReal.ofReal C:=by
  set b:ℝ:=(q+2)/2 with hb
  have hb0:0<b:=by rw [hb];linarith
  have hb2:b<2:=by rw [hb];linarith
  have hqb:q<b:=by rw [hb];linarith
  set qq:ℝ:=b/q with hqq
  have hqq1:1<qq:=by rw [hqq,lt_div_iff₀ hq0];linarith
  set pp:ℝ:=Real.conjExponent qq with hpp
  have hH:pp.HolderConjugate qq:=(Real.HolderConjugate.conjExponent hqq1).symm
  have hpp0:0<pp:=hH.left_pos
  have hqq0:0<qq:=hH.right_pos
  have hqqq:q*qq=b:=by rw [hqq];field_simp
  obtain ⟨CB,NB,hCB⟩:=zQeh hz h5 hb0 hb2
  set k:ℕ:=⌈q*pp⌉₊ with hk
  obtain ⟨K,hK⟩:=zQbw hP2 k hz
  have hkk:q*pp<=((2*(k+1):ℕ):ℝ):=by
    have h1:q*pp<=(k:ℝ):=Nat.le_ceil (q*pp)
    have h2:(0:ℝ)<=k:=Nat.cast_nonneg k
    push_cast
    linarith
  refine ⟨(1+max K 0)^(1/pp)*(max CB 0)^(1/qq),NB,fun n hn μ hμ zQ8=>?_⟩
  haveI:=hμ
  have hmf:Measurable fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      ENNReal.ofReal (‖characteristic U z‖ ^(-q)):=
    Measurable.ennreal_ofReal ((zQ2r z).norm.measurable.pow_const _)
  have hmg:Measurable fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-q)):=
    Measurable.ennreal_ofReal ((OMA.SR.zQ1d hz).norm.measurable.pow_const _)
  rw [zQd7 μ zQ8 hz q]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hH (f:=fun U:Matrix.unitaryGroup (Fin n) ℂ=>
      ENNReal.ofReal (‖characteristic U z‖ ^(-q)))
    (g:=fun U:Matrix.unitaryGroup (Fin n) ℂ=>ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-q)))
    hmf.aemeasurable hmg.aemeasurable).trans ?_
  have hpow:∀ (x:ℝ) (s:ℝ),0<=s->ENNReal.ofReal (‖x‖ ^(-q))^s=ENNReal.ofReal (‖x‖ ^(-(q*s))):=by
    intro x s hs
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs,
       <-Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  have hF :∫⁻ U,ENNReal.ofReal (‖characteristic U z‖ ^(-q))^pp ∂μ<=
      ENNReal.ofReal (1+max K 0):=by
    have hpt:∀ U:Matrix.unitaryGroup (Fin n) ℂ,ENNReal.ofReal (‖characteristic U z‖ ^(-q))^pp<=
        1+ENNReal.ofReal (‖characteristic U z‖ ^(-((2*(k+1):ℕ):ℝ))):=by
      intro U
      have e:=hpow (‖characteristic U z‖) pp hpp0.le
      rw [norm_norm] at e
      rw [e,<-ENNReal.ofReal_one,<-ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal
        (zQ72 (norm_nonneg _) (mul_nonneg hq0.le hpp0.le) hkk)
    calc ∫⁻ U,ENNReal.ofReal (‖characteristic U z‖ ^(-q))^pp ∂μ
        ≤ ∫⁻ U,(1+ENNReal.ofReal (‖characteristic U z‖ ^(-((2*(k+1):ℕ):ℝ)))) ∂μ:=
          lintegral_mono hpt
      _ = 1+∫⁻ U,ENNReal.ofReal (‖characteristic U z‖ ^(-((2*(k+1):ℕ):ℝ))) ∂μ:=by
          rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      _<=1+ENNReal.ofReal K:=add_le_add_right (hK n μ hμ zQ8) 1
      _ ≤ ENNReal.ofReal (1+max K 0):=by
          rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _),ENNReal.ofReal_one]
          exact add_le_add_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) 1
  have hG:∫⁻ U,ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-q))^qq ∂μ<=ENNReal.ofReal (max CB 0):=by
    have e:∀ U:Matrix.unitaryGroup (Fin n) ℂ,ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-q))^qq=
        ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-b)):=by
      intro U
      have e0:=hpow (‖OMA.SR.zQq z U.val‖) qq hqq0.le
      rw [norm_norm,hqqq] at e0
      exact e0
    simp_rw [e]
    exact (hCB n hn μ hμ zQ8).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  calc (∫⁻ U,ENNReal.ofReal (‖characteristic U z‖ ^(-q))^pp ∂μ)^(1/pp)*
        (∫⁻ U,ENNReal.ofReal (‖OMA.SR.zQq z U.val‖ ^(-q))^qq ∂μ)^(1/qq)
      ≤ ENNReal.ofReal (1+max K 0)^(1/pp)*ENNReal.ofReal (max CB 0)^(1/qq):=
        mul_le_mul' (ENNReal.rpow_le_rpow hF (one_div_nonneg.mpr hpp0.le))
          (ENNReal.rpow_le_rpow hG (one_div_nonneg.mpr hqq0.le))
    _ = ENNReal.ofReal ((1+max K 0)^(1/pp)*(max CB 0)^(1/qq)):=by
        have h1:(0:ℝ)<=1+max K 0:=add_nonneg zero_le_one (le_max_right _ _)
        rw [ENNReal.ofReal_rpow_of_nonneg h1 (one_div_nonneg.mpr hpp0.le),
          ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (one_div_nonneg.mpr hqq0.le),
           <-ENNReal.ofReal_mul (Real.rpow_nonneg h1 _)]
end OMA.AB
end
section
open scoped BigOperators Topology
open MeasureTheory Set
namespace OMA.WDCOsc
theorem zQei {φ φ1:ℝ->ℝ} {g g':ℝ->ℂ} {a b:ℝ} (hab:a<=b)
    (hφ:∀ x∈Icc a b,HasDerivAt φ (φ1 x) x) (hφ1:ContinuousOn φ1 (Icc a b))
    (hg:∀ x∈Icc a b,HasDerivAt g (g' x) x) (hg':ContinuousOn g' (Icc a b)):
    ‖∫ x in a..b,g x*((φ1 x:ℂ)*Complex.I*Complex.exp ((φ x:ℂ)*Complex.I))‖
       <= ‖g a‖ + ‖g b‖ +∫ x in a..b, ‖g' x‖ :=by
  have hu:Set.uIcc a b=Icc a b:=Set.uIcc_of_le hab
  have hv:∀ x∈Set.uIcc a b,HasDerivAt (fun y=>Complex.exp ((φ y:ℂ)*Complex.I))
      (Complex.exp ((φ x:ℂ)*Complex.I)*((φ1 x:ℂ)*Complex.I)) x:=by
    intro x hx
    rw [hu] at hx
    exact (((hφ x hx).ofReal_comp).mul_const Complex.I).cexp
  have hcontφ:ContinuousOn φ (Icc a b):=fun x hx=>(hφ x hx).continuousAt.continuousWithinAt
  have hv'c:ContinuousOn
      (fun x=>Complex.exp ((φ x:ℂ)*Complex.I)*((φ1 x:ℂ)*Complex.I)) (Icc a b):=by
    have h1:ContinuousOn (fun x=>(φ x:ℂ)) (Icc a b):=
      Complex.continuous_ofReal.comp_continuousOn hcontφ
    have h2:ContinuousOn (fun x=>(φ1 x:ℂ)) (Icc a b):=
      Complex.continuous_ofReal.comp_continuousOn hφ1
    exact ((h1.mul continuousOn_const).cexp).mul (h2.mul continuousOn_const)
  have key:=intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx=>hg x (by rw [hu] at hx;exact hx)) hv
    (hg'.intervalIntegrable_of_Icc hab) (hv'c.intervalIntegrable_of_Icc hab)
  have e1:∫ x in a..b,g x*((φ1 x:ℂ)*Complex.I*Complex.exp ((φ x:ℂ)*Complex.I))
      =∫ x in a..b,g x*(Complex.exp ((φ x:ℂ)*Complex.I)*((φ1 x:ℂ)*Complex.I)):=by
    congr 1
    funext x
    ring
  rw [e1,key]
  have hn:∀ x, ‖Complex.exp ((φ x:ℂ)*Complex.I)‖ =1:=
    fun x=>Complex.norm_exp_ofReal_mul_I _
  have hI: ‖∫ x in a..b,g' x*Complex.exp ((φ x:ℂ)*Complex.I)‖ <=∫ x in a..b, ‖g' x‖ :=by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq ?_)
    congr 1
    funext x
    rw [norm_mul,hn,mul_one]
  calc ‖g b*Complex.exp ((φ b:ℂ)*Complex.I)-g a*Complex.exp ((φ a:ℂ)*Complex.I)
        -∫ x in a..b,g' x*Complex.exp ((φ x:ℂ)*Complex.I)‖
      ≤ ‖g b*Complex.exp ((φ b:ℂ)*Complex.I)‖ + ‖g a*Complex.exp ((φ a:ℂ)*Complex.I)‖
        + ‖∫ x in a..b,g' x*Complex.exp ((φ x:ℂ)*Complex.I)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖g a‖ + ‖g b‖ +∫ x in a..b, ‖g' x‖ :=by
        rw [norm_mul,norm_mul,hn,hn,mul_one,mul_one]
        linarith
theorem zQi3 {φ φ1 φ2:ℝ->ℝ} {a b s K:ℝ} (hab:a<=b) (hs:0<s)
 (hφ:∀ x∈Icc a b,HasDerivAt φ (φ1 x) x) (hφ1:∀ x∈Icc a b,HasDerivAt φ1 (φ2 x) x)
 (hφ2:ContinuousOn φ2 (Icc a b)) (hlow:∀ x∈Icc a b,s<= |φ1 x|)
 (hK:∀ x∈Icc a b, |φ2 x| <=K):
 ‖∫ x in a..b,Complex.exp ((φ x:ℂ)*Complex.I)‖ <=2/s+(b-a)*K/s^2:=by
 have hne0:∀ x∈Icc a b,φ1 x≠0:=fun x hx h=>by
  have:=hlow x hx
  rw [h,abs_zero] at this
  linarith
 have hne:∀ x∈Icc a b,(φ1 x:ℂ)*Complex.I≠0:=fun x hx=>
  mul_ne_zero (by exact_mod_cast hne0 x hx) Complex.I_ne_zero
 set g:ℝ->ℂ:=fun x=>((φ1 x:ℂ)*Complex.I)⁻¹ with zQka
 set g':ℝ->ℂ:=fun x=>-((φ2 x:ℂ)*Complex.I)/((φ1 x:ℂ)*Complex.I)^2 with zQmr
 have hg:∀ x∈Icc a b,HasDerivAt g (g' x) x:=fun x hx=>
  (((hφ1 x hx).ofReal_comp).mul_const Complex.I).inv (hne x hx)
 have hφ1c:ContinuousOn φ1 (Icc a b):=fun x hx=>(hφ1 x hx).continuousAt.continuousWithinAt
 have hg'c:ContinuousOn g' (Icc a b):=by
  have c1:ContinuousOn (fun x=>(φ1 x:ℂ)*Complex.I) (Icc a b):=
   (Complex.continuous_ofReal.comp_continuousOn hφ1c).mul continuousOn_const
  have c2:ContinuousOn (fun x=>(φ2 x:ℂ)*Complex.I) (Icc a b):=
   (Complex.continuous_ofReal.comp_continuousOn hφ2).mul continuousOn_const
  exact c2.neg.div (c1.pow 2) (fun x hx=>pow_ne_zero 2 (hne x hx))
 have heq:∫ x in a..b,Complex.exp ((φ x:ℂ)*Complex.I)
  =∫ x in a..b,g x*((φ1 x:ℂ)*Complex.I*Complex.exp ((φ x:ℂ)*Complex.I)):=by
  refine intervalIntegral.integral_congr fun x hx=>?_
  rw [Set.uIcc_of_le hab] at hx
  simp only [zQka]
  rw [←mul_assoc,inv_mul_cancel₀ (hne x hx),one_mul]
 rw [heq]
 refine (zQei hab hφ hφ1c hg hg'c).trans ?_
 have hgn:∀ x∈Icc a b, ‖g x‖ <=1/s:=by
  intro x hx
  simp only [zQka]
  rw [norm_inv,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,one_div]
  exact inv_anti₀ hs (hlow x hx)
 have hK0:0<=K:=(abs_nonneg _).trans (hK a ⟨le_rfl,hab⟩)
 have hg'n:∀ x∈Icc a b, ‖g' x‖ <=K/s^2:=by
  intro x hx
  simp only [zQmr,norm_div,norm_neg,norm_pow,norm_mul,Complex.norm_I,mul_one,
   Complex.norm_real,Real.norm_eq_abs]
  exact div_le_div₀ hK0 (hK x hx) (by positivity) (pow_le_pow_left₀ hs.le (hlow x hx) 2)
 have hint:∫ x in a..b, ‖g' x‖ <=(b-a)*K/s^2:=by
  have:=intervalIntegral.integral_mono_on (μ:=volume) hab
   (hg'c.norm.intervalIntegrable_of_Icc hab) intervalIntegrable_const (fun x hx=>hg'n x hx)
  simpa using this
 have h1:=hgn a ⟨le_rfl,hab⟩
 have h2:=hgn b ⟨hab,le_rfl⟩
 have:(b-a)*(K/s^2)=(b-a)*K/s^2:=by ring
 have h2s:2/s=1/s+1/s:=by ring
 linarith
theorem zQi4 {φ φ1 φ2:ℝ->ℝ} {a b μ:ℝ} (hab:a<=b) (hμ:0<μ)
    (hφ:∀ x∈Icc a b,HasDerivAt φ (φ1 x) x) (hφ1:∀ x∈Icc a b,HasDerivAt φ1 (φ2 x) x)
    (hφ2:ContinuousOn φ2 (Icc a b))
    (zQhf:(∀ x∈Icc a b,μ<=φ2 x)∨(∀ x∈Icc a b,φ2 x<=-μ)):
    ‖∫ x in a..b,Complex.exp ((φ x:ℂ)*Complex.I)‖ <=(1+2*Real.pi)/Real.sqrt μ:=by
  set δ:=Real.sqrt μ with hδ
  have hδ0:0<δ:=Real.sqrt_pos.2 hμ
  have hδ2:δ^2=μ:=Real.sq_sqrt hμ.le
  have hφ1c:ContinuousOn φ1 (Icc a b):=fun x hx=>(hφ1 x hx).continuousAt.continuousWithinAt
  have hφc:ContinuousOn φ (Icc a b):=fun x hx=>(hφ x hx).continuousAt.continuousWithinAt
  set w:ℝ->ℝ:=fun x=>φ1 x^2+δ^2 with hw
  have hw0:∀ x,0<w x:=fun x=>by simp only [hw];positivity
  have hwc:ContinuousOn w (Icc a b):=(hφ1c.pow 2).add continuousOn_const
  obtain ⟨σ,hσ,hσabs⟩:∃ σ:ℝ, |σ| =1∧∀ x∈Icc a b, |φ2 x| =σ*φ2 x∧μ<= |φ2 x| :=by
    rcases zQhf with h | h
    · exact ⟨1,by simp,fun x hx=>⟨by rw [one_mul,abs_of_pos (hμ.trans_le (h x hx))],
        by rw [abs_of_pos (hμ.trans_le (h x hx))];exact h x hx⟩⟩
    · refine ⟨-1,by simp,fun x hx=>⟨?_,?_⟩⟩
      · rw [abs_of_neg (by linarith [h x hx]),neg_one_mul]
      · rw [abs_of_neg (by linarith [h x hx])];linarith [h x hx]
  have zQob:∫ x in a..b, |φ2 x| /w x<=Real.pi/δ:=by
    set D:ℝ->ℝ:=fun x=>1/(1+(φ1 x/δ)^2)*(φ2 x/δ) with hD
    have hDd:∀ x∈Set.uIcc a b,HasDerivAt (fun y=>Real.arctan (φ1 y/δ)) (D x) x:=by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact ((hφ1 x hx).div_const δ).arctan
    have hDc:ContinuousOn D (Icc a b):=by
      refine ContinuousOn.mul ?_ (hφ2.div_const δ)
      refine continuousOn_const.div (continuousOn_const.add ((hφ1c.div_const δ).pow 2)) ?_
      intro x _;positivity
    have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt hDd (hDc.intervalIntegrable_of_Icc hab)
    have hpt:∀ x∈Set.uIcc a b, |φ2 x| /w x=σ*(1/δ)*D x:=by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      rw [(hσabs x hx).1]
      simp only [hw,hD]
      field_simp
      ring
    rw [intervalIntegral.integral_congr hpt,intervalIntegral.integral_const_mul,hFTC]
    have h1:=Real.arctan_lt_pi_div_two (φ1 b/δ)
    have h2:=Real.neg_pi_div_two_lt_arctan (φ1 b/δ)
    have h3:=Real.arctan_lt_pi_div_two (φ1 a/δ)
    have h4:=Real.neg_pi_div_two_lt_arctan (φ1 a/δ)
    have hb: |Real.arctan (φ1 b/δ)-Real.arctan (φ1 a/δ)| <=Real.pi:=by
      rw [abs_le];constructor<;>linarith
    calc σ*(1/δ)*(Real.arctan (φ1 b/δ)-Real.arctan (φ1 a/δ))
         <= |σ*(1/δ)*(Real.arctan (φ1 b/δ)-Real.arctan (φ1 a/δ))| :=le_abs_self _
      _ = (1/δ)* |Real.arctan (φ1 b/δ)-Real.arctan (φ1 a/δ)| :=by
          rw [abs_mul,abs_mul,hσ,one_mul,abs_of_pos (by positivity:(0:ℝ)<1/δ)]
      _<=(1/δ)*Real.pi:=mul_le_mul_of_nonneg_left hb (by positivity)
      _=Real.pi/δ:=by ring
  set g:ℝ->ℂ:=fun x=>((φ1 x/w x:ℝ):ℂ)*(-Complex.I) with hg
  set ρ':ℝ->ℝ:=fun x=>(φ2 x*w x-φ1 x*(2*φ1 x*φ2 x))/w x^2 with hρ'
  have hρd:∀ x∈Icc a b,HasDerivAt (fun y=>φ1 y/w y) (ρ' x) x:=by
    intro x hx
    have hwd:HasDerivAt w (2*φ1 x*φ2 x) x:=by
      have:=((hφ1 x hx).pow 2).add_const (δ^2)
      refine this.congr_deriv ?_
      simp only [Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one]
      try ring
    exact (hφ1 x hx).div hwd (hw0 x).ne'
  have hgd:∀ x∈Icc a b,HasDerivAt g (((ρ' x:ℝ):ℂ)*(-Complex.I)) x:=fun x hx=>
    ((hρd x hx).ofReal_comp).mul_const _
  have hρ'c:ContinuousOn ρ' (Icc a b):=by
    refine ContinuousOn.div ?_ (hwc.pow 2) (fun x _=>by positivity)
    exact (hφ2.mul hwc).sub (hφ1c.mul ((continuousOn_const.mul hφ1c).mul hφ2))
  have hg'c:ContinuousOn (fun x=>((ρ' x:ℝ):ℂ)*(-Complex.I)) (Icc a b):=
    (Complex.continuous_ofReal.comp_continuousOn hρ'c).mul continuousOn_const
  have zQ2c:∀ x,Complex.exp ((φ x:ℂ)*Complex.I)
      = g x*((φ1 x:ℂ)*Complex.I*Complex.exp ((φ x:ℂ)*Complex.I))
        +((δ^2/w x:ℝ):ℂ)*Complex.exp ((φ x:ℂ)*Complex.I):=by
    intro x
    have h1:((φ1 x/w x:ℝ):ℂ)*(-Complex.I)*((φ1 x:ℂ)*Complex.I)
        +((δ^2/w x:ℝ):ℂ)=1:=by
      have e:((φ1 x/w x:ℝ):ℂ)*(-Complex.I)*((φ1 x:ℂ)*Complex.I)
          =((φ1 x^2/w x:ℝ):ℂ):=by
        push_cast
        linear_combination (-(φ1 x:ℂ)^2/(w x:ℂ))*Complex.I_sq
      rw [e,<-Complex.ofReal_add,<-add_div,show φ1 x^2+δ^2=w x from rfl,
        div_self (hw0 x).ne',Complex.ofReal_one]
    calc Complex.exp ((φ x:ℂ)*Complex.I)=1*Complex.exp ((φ x:ℂ)*Complex.I):=
          (one_mul _).symm
      _ = _:=by
          rw [←h1]
          simp only [hg]
          ring
  have zQhg:ContinuousOn (fun x=>Complex.exp ((φ x:ℂ)*Complex.I)) (Icc a b):=
    ((Complex.continuous_ofReal.comp_continuousOn hφc).mul continuousOn_const).cexp
  have hgc:ContinuousOn g (Icc a b):=fun x hx=>(hgd x hx).continuousAt.continuousWithinAt
  have zQoc:IntervalIntegrable
      (fun x=>g x*((φ1 x:ℂ)*Complex.I*Complex.exp ((φ x:ℂ)*Complex.I))) volume a b:=
    (hgc.mul (((Complex.continuous_ofReal.comp_continuousOn hφ1c).mul continuousOn_const).mul
      zQhg)).intervalIntegrable_of_Icc hab
  have hwic:ContinuousOn (fun x=>((δ^2/w x:ℝ):ℂ)) (Icc a b):=
    Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div hwc fun x _=>(hw0 x).ne')
  have zQ8g:IntervalIntegrable
      (fun x=>((δ^2/w x:ℝ):ℂ)*Complex.exp ((φ x:ℂ)*Complex.I)) volume a b:=
    (hwic.mul zQhg).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_congr (fun x _=>zQ2c x),intervalIntegral.integral_add zQoc zQ8g]
  have zQmt : ‖∫ x in a..b,g x*((φ1 x:ℂ)*Complex.I*Complex.exp ((φ x:ℂ)*Complex.I))‖
       <=1/δ+Real.pi/δ:=by
    refine (zQei hab hφ hφ1c hgd hg'c).trans ?_
    have hgn:∀ x, ‖g x‖ <=1/(2*δ):=by
      intro x
      simp only [hg,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_div,abs_of_pos (hw0 x),div_le_div_iff₀ (hw0 x) (by positivity)]
      simp only [hw]
      nlinarith [sq_nonneg (|φ1 x| -δ),sq_abs (φ1 x)]
    have hg'n:∀ x∈Icc a b, ‖((ρ' x:ℝ):ℂ)*(-Complex.I)‖ <= |φ2 x| /w x:=by
      intro x _
      simp only [norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        hρ']
      rw [abs_div,abs_of_pos (pow_pos (hw0 x) 2),div_le_div_iff₀ (pow_pos (hw0 x) 2) (hw0 x)]
      have e:φ2 x*w x-φ1 x*(2*φ1 x*φ2 x)=φ2 x*(δ^2-φ1 x^2):=by
        simp only [hw];ring
      rw [e,abs_mul]
      have hle: |δ^2-φ1 x^2| <=w x:=by
        simp only [hw];rw [abs_le];constructor<;>nlinarith [sq_nonneg (φ1 x),sq_nonneg δ]
      calc |φ2 x| * |δ^2-φ1 x^2| *w x<= |φ2 x| *w x*w x:=by
            gcongr
        _= |φ2 x| *w x^2:=by ring
    have hI:∫ x in a..b, ‖((ρ' x:ℝ):ℂ)*(-Complex.I)‖ <=∫ x in a..b, |φ2 x| /w x:=
      intervalIntegral.integral_mono_on hab (hg'c.norm.intervalIntegrable_of_Icc hab)
        ((hφ2.abs.div hwc fun x _=>(hw0 x).ne').intervalIntegrable_of_Icc hab) hg'n
    have:=hgn a
    have:=hgn b
    have h2d:1/(2*δ)+1/(2*δ)=1/δ:=by field_simp;ring
    linarith
  have zQl4 : ‖∫ x in a..b,((δ^2/w x:ℝ):ℂ)*Complex.exp ((φ x:ℂ)*Complex.I)‖
       <=Real.pi/δ:=by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hpt:∀ x∈Icc a b, ‖((δ^2/w x:ℝ):ℂ)*Complex.exp ((φ x:ℂ)*Complex.I)‖
         <=(δ^2/μ)*(|φ2 x| /w x):=by
      intro x hx
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by have:=hw0 x;positivity)]
      rw [div_mul_div_comm,div_le_div_iff₀ (hw0 x) (by have:=hw0 x;positivity)]
      have:=(hσabs x hx).2
      have hw':=hw0 x
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg δ) hw'.le) (sub_nonneg.2 this)]
    calc ∫ x in a..b, ‖((δ^2/w x:ℝ):ℂ)*Complex.exp ((φ x:ℂ)*Complex.I)‖
        ≤ ∫ x in a..b,(δ^2/μ)*(|φ2 x| /w x):=
          intervalIntegral.integral_mono_on hab ((hwic.mul zQhg).norm.intervalIntegrable_of_Icc hab)
            ((continuousOn_const.mul (hφ2.abs.div hwc fun x _=>(hw0 x).ne')).intervalIntegrable_of_Icc
              hab) hpt
      _=(δ^2/μ)*∫ x in a..b, |φ2 x| /w x:=intervalIntegral.integral_const_mul _ _
      _<=(δ^2/μ)*(Real.pi/δ):=mul_le_mul_of_nonneg_left zQob (by positivity)
      _=Real.pi/δ:=by rw [hδ2,div_self hμ.ne',one_mul]
  calc ‖(∫ x in a..b,g x*((φ1 x:ℂ)*Complex.I*Complex.exp ((φ x:ℂ)*Complex.I)))
        +∫ x in a..b,((δ^2/w x:ℝ):ℂ)*Complex.exp ((φ x:ℂ)*Complex.I)‖
       <=(1/δ+Real.pi/δ)+Real.pi/δ:=(norm_add_le _ _).trans (add_le_add zQmt zQl4)
    _=(1+2*Real.pi)/δ:=by ring
theorem zQj5 {φ:ℝ->ℝ} {A A':ℝ->ℂ} {a b B:ℝ} (hab:a<=b)
    (hφ:ContinuousOn φ (Icc a b))
    (hA:∀ x∈Icc a b,HasDerivAt A (A' x) x) (hA':ContinuousOn A' (Icc a b))
    (hB:∀ x∈Icc a b, ‖∫ t in a..x,Complex.exp ((φ t:ℂ)*Complex.I)‖ <=B):
    ‖∫ x in a..b,A x*Complex.exp ((φ x:ℂ)*Complex.I)‖ <=B*(‖A b‖ +∫ x in a..b, ‖A' x‖):=by
  let e:ℝ->ℂ:=fun x=>Complex.exp ((φ x:ℂ)*Complex.I)
  let H:ℝ->ℂ:=fun x=>∫ t in a..x,e t
  have zQ8h:ContinuousOn e (Icc a b):=
    ((Complex.continuous_ofReal.comp_continuousOn hφ).mul continuousOn_const).cexp
  have zQkb:Set.uIcc a b=Set.Icc a b:=Set.uIcc_of_le hab
  have zQae:∀ x∈Set.uIcc a b,HasDerivWithinAt H (e x) (Set.uIcc a b) x:=by
    rw [zQkb]
    intro x hx
    have zQig:IntervalIntegrable e volume a x:=
      (zQ8h.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have:Fact (x∈Set.Icc a b):=⟨hx⟩
    have zQl5:StronglyMeasurableAtFilter e (𝓝[Set.Icc a b] x) volume:=
      zQ8h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    exact intervalIntegral.integral_hasDerivWithinAt_right zQig zQl5 (zQ8h x hx)
  have zQaf:∀ x∈Set.uIcc a b,HasDerivWithinAt A (A' x) (Set.uIcc a b) x:=by
    rw [zQkb];exact fun x hx=>(hA x hx).hasDerivWithinAt
  have zQih:IntervalIntegrable e volume a b:=zQ8h.intervalIntegrable_of_Icc hab
  have zQc2:IntervalIntegrable A' volume a b:=hA'.intervalIntegrable_of_Icc hab
  have h1:IntervalIntegrable (fun x=>e x*A x) volume a b:=
    zQih.mul_continuousOn (fun x hx=>(zQaf x hx).continuousWithinAt)
  have h2:IntervalIntegrable (fun x=>H x*A' x) volume a b:=
    zQc2.continuousOn_mul (fun x hx=>(zQae x hx).continuousWithinAt)
  have htot:=intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
    (fun x hx=>(zQae x hx).continuousWithinAt)
    (fun x hx=>(zQaf x hx).continuousWithinAt)
    (fun x hx=>((zQae x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (fun x hx=>((zQaf x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    zQih zQc2
  rw [intervalIntegral.integral_add h1 h2] at htot
  have hHa:H a=0:=intervalIntegral.integral_same
  have zQmu:∫ x in a..b,A x*e x=H b*A b-∫ x in a..b,H x*A' x:=by
    have zQ5m:(∫ x in a..b,A x*e x)=∫ x in a..b,e x*A x:=
      intervalIntegral.integral_congr fun x _=>mul_comm _ _
    rw [zQ5m,eq_sub_of_add_eq htot,hHa,zero_mul,sub_zero]
  change ‖∫ x in a..b,A x*e x‖ <=_
  rw [zQmu]
  calc ‖H b*A b-∫ x in a..b,H x*A' x‖
       <= ‖H b*A b‖ + ‖∫ x in a..b,H x*A' x‖ :=norm_sub_le _ _
    _ ≤ B* ‖A b‖ +∫ x in a..b,B* ‖A' x‖ :=by
      gcongr
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB b ⟨hab,le_rfl⟩) (norm_nonneg _)
      · refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (zQc2.norm.const_mul B)
        refine Filter.Eventually.of_forall fun x hx=>?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _)
    _ =B*(‖A b‖ +∫ x in a..b, ‖A' x‖):=by
      rw [intervalIntegral.integral_const_mul,mul_add]
end OMA.WDCOsc
open scoped BigOperators Topology
open MeasureTheory Set
namespace OMA.WDCOsc
theorem zQfh {φ φ1 φ2 φ3:ℝ->ℝ} {A A':ℝ->ℂ} {p q c K lam:ℝ}
    (hpq:p<=q) (hc:0<c) (hlam:1<=lam) (hh:(q-p)*K<=c/4)
    (hφ:∀ x∈Icc p q,HasDerivAt φ (φ1 x) x) (hφ1:∀ x∈Icc p q,HasDerivAt φ1 (φ2 x) x)
    (hφ2:∀ x∈Icc p q,HasDerivAt φ2 (φ3 x) x)
    (hK3:∀ x∈Icc p q, |φ3 x| <=K*lam) (hK2:∀ x∈Icc p q, |φ2 x| <=K*lam)
    (hmax:∀ x∈Icc p q,c*lam<=max |φ1 x| |φ2 x|)
    (hA:∀ x∈Icc p q,HasDerivAt A (A' x) x) (hA':ContinuousOn A' (Icc p q)):
    ‖∫ x in p..q,A x*Complex.exp ((φ x:ℂ)*Complex.I)‖
      ≤ (2/c+(q-p)*K/c^2+2*(1+2*Real.pi)/Real.sqrt c)/Real.sqrt lam
        *(‖A q‖ +∫ x in p..q, ‖A' x‖):=by
  have zQhh:0<lam:=by linarith
  have hsl:0<Real.sqrt lam:=Real.sqrt_pos.2 zQhh
  have hsc:0<Real.sqrt c:=Real.sqrt_pos.2 hc
  have zQl6:Real.sqrt lam<=lam:=by
    have h1:1<=Real.sqrt lam:=by
      rw [show (1:ℝ)=Real.sqrt 1 by simp];exact Real.sqrt_le_sqrt hlam
    nlinarith [Real.mul_self_sqrt zQhh.le]
  have hφc:ContinuousOn φ (Icc p q):=fun x hx=>(hφ x hx).continuousAt.continuousWithinAt
  have hφ2c:ContinuousOn φ2 (Icc p q):=fun x hx=>(hφ2 x hx).continuousAt.continuousWithinAt
  have hK0:0<=K:=by
    have:=(abs_nonneg _).trans (hK2 p ⟨le_rfl,hpq⟩)
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hlip:∀ x∈Icc p q, |φ2 x-φ2 p| <=c*lam/4:=by
    intro x hx
    have:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=φ2) (f':=φ3)
      (C:=K*lam) (s:=Icc p q) (fun y hy=>(hφ2 y hy).hasDerivWithinAt)
      (fun y hy=>by rw [Real.norm_eq_abs];exact hK3 y hy) (convex_Icc p q) ⟨le_rfl,hpq⟩ hx
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at this
    calc |φ2 x-φ2 p| <=K*lam* |x-p| :=this
      _ ≤ K*lam*(q-p):=by
          gcongr
          rw [abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.2]
      _=(q-p)*K*lam:=by ring
      _<=c/4*lam:=by gcongr
      _=c*lam/4:=by ring
  refine zQj5 hpq hφc hA hA' fun x hx=>?_
  have hpx:p<=x:=hx.1
  have zQr:Icc p x⊆Icc p q:=Icc_subset_Icc_right hx.2
  have hX:0<=2/c:=by positivity
  have hY:0<=(q-p)*K/c^2:=by
    have:0<=q-p:=by linarith
    positivity
  have hZ:0<=2*(1+2*Real.pi)/Real.sqrt c:=by
    have:=Real.pi_pos
    positivity
  by_cases hcase:c*lam/2<= |φ2 p|
  · have hμ:0<c*lam/4:=by positivity
    have zQhf:(∀ y∈Icc p x,c*lam/4<=φ2 y)∨(∀ y∈Icc p x,φ2 y<=-(c*lam/4)):=by
      rcases le_abs.1 hcase with h | h
      · left
        intro y hy
        have:=hlip y (zQr hy)
        rw [abs_le] at this
        linarith [this.1]
      · right
        intro y hy
        have:=hlip y (zQr hy)
        rw [abs_le] at this
        linarith [this.2]
    refine (zQi4 hpx hμ (fun y hy=>hφ y (zQr hy)) (fun y hy=>hφ1 y (zQr hy))
      (hφ2c.mono zQr) zQhf).trans ?_
    have hs4:Real.sqrt (c*lam/4)=Real.sqrt c*Real.sqrt lam/2:=by
      rw [Real.sqrt_div' _ (by norm_num:(0:ℝ)<=4),Real.sqrt_mul hc.le,
        show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
    rw [hs4]
    have hsc':=hsc.ne'
    have hsl':=hsl.ne'
    have:(1+2*Real.pi)/(Real.sqrt c*Real.sqrt lam/2)
        =2*(1+2*Real.pi)/Real.sqrt c/Real.sqrt lam:=by
      first | (field_simp;ring) | field_simp | ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hsl.le
  · push_neg at hcase
    have hlow:∀ y∈Icc p x,c*lam<= |φ1 y| :=by
      intro y hy
      have h1:=hlip y (zQr hy)
      have h2: |φ2 y| <c*lam:=by
        have:=abs_sub_abs_le_abs_sub (φ2 y) (φ2 p)
        nlinarith
      rcases le_max_iff.1 (hmax y (zQr hy)) with h | h
      · exact h
      · exact absurd h (not_le.2 h2)
    refine (zQi3 hpx (by positivity:0<c*lam) (fun y hy=>hφ y (zQr hy))
      (fun y hy=>hφ1 y (zQr hy)) (hφ2c.mono zQr) hlow (fun y hy=>hK2 y (zQr hy))).trans ?_
    have hc':=hc.ne'
    have hl':=zQhh.ne'
    have e:2/(c*lam)+(x-p)*(K*lam)/(c*lam)^2
        =(2/c+(x-p)*K/c^2)/lam:=by
      first | (field_simp;ring) | field_simp | ring
    rw [e]
    have hxp:(x-p)*K/c^2<=(q-p)*K/c^2:=by
      gcongr
      linarith [hx.2]
    have hnum:0<=2/c+(x-p)*K/c^2:=by
      have:0<=x-p:=by linarith
      positivity
    calc (2/c+(x-p)*K/c^2)/lam<=(2/c+(x-p)*K/c^2)/Real.sqrt lam:=
          div_le_div_of_nonneg_left hnum hsl zQl6
      _ ≤ (2/c+(q-p)*K/c^2+2*(1+2*Real.pi)/Real.sqrt c)/Real.sqrt lam:=
          div_le_div_of_nonneg_right (by linarith) hsl.le
theorem zQi5 {φ φ1 φ2 φ3:ℝ->ℝ} {A A':ℝ->ℂ} {a b c K lam M:ℝ} (N:ℕ)
    (hab:a<=b) (hc:0<c) (hlam:1<=lam) (hN:0<N) (hh:(b-a)/N*K<=c/4)
    (hφ:∀ x∈Icc a b,HasDerivAt φ (φ1 x) x) (hφ1:∀ x∈Icc a b,HasDerivAt φ1 (φ2 x) x)
    (hφ2:∀ x∈Icc a b,HasDerivAt φ2 (φ3 x) x)
    (hK3:∀ x∈Icc a b, |φ3 x| <=K*lam) (hK2:∀ x∈Icc a b, |φ2 x| <=K*lam)
    (hmax:∀ x∈Icc a b,c*lam<=max |φ1 x| |φ2 x|)
    (hA:∀ x∈Icc a b,HasDerivAt A (A' x) x) (hA':ContinuousOn A' (Icc a b))
    (hM:∀ x∈Icc a b, ‖A x‖ <=M):
    ‖∫ x in a..b,A x*Complex.exp ((φ x:ℂ)*Complex.I)‖
      ≤ (2/c+(b-a)/N*K/c^2+2*(1+2*Real.pi)/Real.sqrt c)/Real.sqrt lam
        *(N*M+∫ x in a..b, ‖A' x‖):=by
  set h:ℝ:=(b-a)/N with zQod
  have hN':(0:ℝ)<N:=by exact_mod_cast hN
  have hh0:0<=h:=div_nonneg (by linarith) hN'.le
  set t:ℕ->ℝ:=fun k=>a+k*h with zQb9
  have ht0:t 0=a:=by simp [zQb9]
  have htN:t N=b:=by
    simp only [zQb9,zQod]
    have:=hN'.ne'
    first | (field_simp;ring) | field_simp | ring
  have zQhi:∀ k,t (k+1)-t k=h:=by
    intro k
    simp only [zQb9]
    push_cast
    ring
  have hin:∀ k<N,Icc (t k) (t (k+1))⊆Icc a b:=by
    intro k hk
    apply Icc_subset_Icc
    · simp only [zQb9]
      have:(0:ℝ)<=k*h:=by positivity
      linarith
    · have hk':((k+1:ℕ):ℝ)<=N:=by exact_mod_cast hk
      rw [←htN]
      simp only [zQb9]
      have:=mul_le_mul_of_nonneg_right hk' hh0
      linarith
  have hle:∀ k,t k<=t (k+1):=fun k=>by linarith [zQhi k]
  have hφc:ContinuousOn φ (Icc a b):=fun x hx=>(hφ x hx).continuousAt.continuousWithinAt
  have hAc:ContinuousOn A (Icc a b):=fun x hx=>(hA x hx).continuousAt.continuousWithinAt
  have hfc:ContinuousOn (fun x=>A x*Complex.exp ((φ x:ℂ)*Complex.I)) (Icc a b):=
    hAc.mul ((Complex.continuous_ofReal.comp_continuousOn hφc).mul continuousOn_const).cexp
  have hint:∀ k<N,IntervalIntegrable (fun x=>A x*Complex.exp ((φ x:ℂ)*Complex.I))
      volume (t k) (t (k+1)):=
    fun k hk=>(hfc.mono (hin k hk)).intervalIntegrable_of_Icc (hle k)
  have zQoe:∀ k<N,IntervalIntegrable (fun x=> ‖A' x‖) volume (t k) (t (k+1)):=
    fun k hk=>((hA'.norm).mono (hin k hk)).intervalIntegrable_of_Icc (hle k)
  have hsum:=intervalIntegral.sum_integral_adjacent_intervals hint
  have zQkc:=intervalIntegral.sum_integral_adjacent_intervals zQoe
  rw [ht0,htN] at hsum zQkc
  rw [←hsum,<-zQkc]
  set B:=(2/c+h*K/c^2+2*(1+2*Real.pi)/Real.sqrt c)/Real.sqrt lam with hB
  have hK0:0<=K:=by
    have:=(abs_nonneg _).trans (hK2 a ⟨le_rfl,hab⟩)
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hB0:0<=B:=by
    have:=Real.pi_pos
    have:0<Real.sqrt c:=Real.sqrt_pos.2 hc
    positivity
  have zQmv:∀ k∈Finset.range N,
      ‖∫ x in t k..t (k+1),A x*Complex.exp ((φ x:ℂ)*Complex.I)‖
         <=B*(M+∫ x in t k..t (k+1), ‖A' x‖):=by
    intro k hk
    have hk':=Finset.mem_range.1 hk
    have hs:=hin k hk'
    have:=zQfh (hle k) hc hlam (by rw [zQhi k];exact hh)
      (fun x hx=>hφ x (hs hx)) (fun x hx=>hφ1 x (hs hx)) (fun x hx=>hφ2 x (hs hx))
      (fun x hx=>hK3 x (hs hx)) (fun x hx=>hK2 x (hs hx)) (fun x hx=>hmax x (hs hx))
      (fun x hx=>hA x (hs hx)) (hA'.mono hs)
    rw [zQhi k] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hB0)
    have:=hM (t (k+1)) (hs ⟨hle k,le_rfl⟩)
    linarith
  calc ‖∑ k∈Finset.range N,∫ x in t k..t (k+1),A x*Complex.exp ((φ x:ℂ)*Complex.I)‖
      ≤ ∑ k∈Finset.range N, ‖∫ x in t k..t (k+1),A x*Complex.exp ((φ x:ℂ)*Complex.I)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k∈Finset.range N,B*(M+∫ x in t k..t (k+1), ‖A' x‖):=
        Finset.sum_le_sum zQmv
    _ = B *(N*M+∑ k∈Finset.range N,∫ x in t k..t (k+1), ‖A' x‖):=by
        rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
          nsmul_eq_mul]
end OMA.WDCOsc
open scoped BigOperators Topology ComplexConjugate
open MeasureTheory Set
namespace OMA.WDCOsc
theorem zQi6 (v r:ℂ) {ρ R ε:ℝ} (hρ:0<ρ) (hρr:ρ<=r.re) (hR: ‖r‖ <=R)
 (hε0:0<=ε) (hε:ε*(ρ+R)<=ρ/2) (hερ:ε<=ρ/2):
 ε* ‖v‖ <=max |v.re| |(Complex.I*r*v).re| :=by
 have hre:(Complex.I*r*v).re=-(r.re*v.im+r.im*v.re):=by
  simp [Complex.mul_re,Complex.mul_im]
  ring
 by_cases h:ε* ‖v‖ <= |v.re|
 · exact le_max_of_le_left h
 · push_neg at h
   refine le_max_of_le_right ?_
   rw [hre,abs_neg]
   have hv: ‖v‖ <= |v.re| + |v.im| :=Complex.norm_le_abs_re_add_abs_im v
   have hrim: |r.im| <=R:=(Complex.abs_im_le_norm r).trans hR
   have hvn:0<= ‖v‖ :=norm_nonneg v
   have hRρ:ρ<=R:=hρr.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm r).trans hR))
   have hε1:ε<=1/4:=by nlinarith [mul_le_mul_of_nonneg_left hRρ hε0]
   have h1:r.re* |v.im| - |r.im| * |v.re| <= |r.re*v.im+r.im*v.re| :=by
    have:=abs_sub_abs_le_abs_sub (r.re*v.im) (-(r.im*v.re))
    rwa [sub_neg_eq_add,abs_neg,abs_mul,abs_mul,abs_of_pos (hρ.trans_le hρr)] at this
   have hvim: ‖v‖ -ε* ‖v‖ <= |v.im| :=by linarith
   have hpos:0<= ‖v‖ -ε* ‖v‖ :=by nlinarith
   have hA:ρ*(‖v‖ -ε* ‖v‖)<=r.re* |v.im| :=
    mul_le_mul hρr hvim hpos (hρ.le.trans hρr)
   have hB: |r.im| * |v.re| <=R*(ε* ‖v‖):=
    mul_le_mul hrim h.le (abs_nonneg _) (by linarith [abs_nonneg r.im])
   nlinarith [mul_le_mul_of_nonneg_right hε hvn,mul_le_mul_of_nonneg_right hερ hvn]
lemma zQ4d {f:ℝ->ℂ} {f':ℂ} {x:ℝ} (h:HasDerivAt f f' x):
 HasDerivAt (fun y=>(f y).re) f'.re x:=by
 have h2:HasDerivAt (fun y=>Complex.reCLM (f y)) (Complex.reCLM f') x:=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
 simpa only [Complex.reCLM_apply] using h2
lemma zQkt (u w D:ℂ):
 -(u*(u+w))/D^3=Complex.I*((u+w)/D)*(Complex.I*u/D^2):=by
 linear_combination (-(u*(u+w))/D^3)*Complex.I_sq
theorem zQd8 (z:ℂ) (hz: ‖z‖ <1):∃ C:ℝ,∀ ξ:ℂ,1<= ‖ξ‖ ->∀ m:ℤ, ‖∫ θ in Set.Ioo (-Real.pi) Real.pi,Complex.exp ((((starRingEnd ℂ) (1/(Complex.exp (θ*Complex.I)-z))*ξ).re:ℂ)*Complex.I)*Complex.exp (m*θ*Complex.I)‖ <=C*(1+ |(m:ℝ)|)* ‖ξ‖ ^(-(1:ℝ)/2):=by
  have hz0:0<= ‖z‖ :=norm_nonneg z
  have hz1:0<1- ‖z‖ :=by linarith
  obtain ⟨u,hu⟩:∃ u:ℝ->ℂ,u=fun θ:ℝ=>Complex.exp (-((θ:ℂ)*Complex.I)):=⟨_,rfl⟩
  obtain ⟨D,zQdc⟩:∃ D:ℝ->ℂ,D=fun θ=>u θ-conj z:=⟨_,rfl⟩
  have hDθ:∀ θ,D θ=u θ-conj z:=fun θ=>by rw [zQdc]
  have hun:∀ θ, ‖u θ‖ =1:=by
    intro θ
    simp only [hu,Complex.norm_exp]
    simp
  have zQkd:∀ θ,1- ‖z‖ <= ‖D θ‖ :=by
    intro θ
    have:=norm_sub_norm_le (u θ) (conj z)
    rw [hun,Complex.norm_conj] at this
    rw [hDθ]
    exact this
  have hDup:∀ θ, ‖D θ‖ <=1+ ‖z‖ :=by
    intro θ
    have:=norm_sub_le (u θ) (conj z)
    rw [hun,Complex.norm_conj] at this
    rw [hDθ]
    exact this
  have hD0:∀ θ,D θ≠0:=fun θ h=>by
    have:=zQkd θ
    rw [h,norm_zero] at this
    linarith
  obtain ⟨G0,zQii⟩:∃ G:ℝ->ℂ,G=fun θ=>(D θ)⁻¹:=⟨_,rfl⟩
  obtain ⟨G1,zQba⟩:∃ G:ℝ->ℂ,G=fun θ=>Complex.I*u θ/D θ^2:=⟨_,rfl⟩
  obtain ⟨G2,zQbb⟩:∃ G:ℝ->ℂ,G=fun θ=>-(u θ*(u θ+conj z))/D θ^3:=⟨_,rfl⟩
  obtain ⟨G3,zQij⟩:∃ G:ℝ->ℂ,G=fun θ=>
    Complex.I*u θ*((2*u θ+conj z)*D θ-3*(u θ*(u θ+conj z)))/D θ^4:=
    ⟨_,rfl⟩
  have huc:Continuous u:=by rw [hu];fun_prop
  have hDc:Continuous D:=by rw [zQdc];exact huc.sub continuous_const
  have hud:∀ θ,HasDerivAt u (-Complex.I*u θ) θ:=by
    intro θ
    have h1:=((((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).neg).cexp
    rw [hu]
    refine h1.congr_deriv ?_
    try simp only [Pi.neg_apply,id]
    try push_cast
    ring
  have hDd:∀ θ,HasDerivAt D (-Complex.I*u θ) θ:=by
    intro θ
    rw [zQdc]
    exact (hud θ).sub_const _
  have hG0d:∀ θ,HasDerivAt G0 (G1 θ) θ:=by
    intro θ
    rw [zQii,zQba]
    refine ((hDd θ).inv (hD0 θ)).congr_deriv ?_
    ring
  have hG1d:∀ θ,HasDerivAt G1 (G2 θ) θ:=by
    intro θ
    have h:=((hud θ).const_mul Complex.I).div ((hDd θ).pow 2) (pow_ne_zero 2 (hD0 θ))
    rw [zQba,zQbb]
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 (hD0 θ))) (pow_ne_zero 3 (hD0 θ)),hDθ]
    linear_combination (-(u θ*(u θ-conj z)^5-2*u θ^2*(u θ-conj z)^4))*
      Complex.I_sq
  have hG2d:∀ θ,HasDerivAt G2 (G3 θ) θ:=by
    intro θ
    have hN:HasDerivAt (fun y=>-(u y*(u y+conj z)))
        (-((-Complex.I*u θ)*(u θ+conj z)+u θ*(-Complex.I*u θ))) θ:=
      ((hud θ).mul ((hud θ).add_const _)).neg
    have h:=hN.div ((hDd θ).pow 3) (pow_ne_zero 3 (hD0 θ))
    rw [zQbb,zQij]
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply,Nat.cast_ofNat,show (3:ℕ)-1=2 from rfl]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 (hD0 θ))) (pow_ne_zero 4 (hD0 θ))]
    ring
  have hG2c:Continuous G2:=by
    rw [zQbb]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun θ=>pow_ne_zero 3 (hD0 θ))
  have hG3c:Continuous G3:=by
    rw [zQij]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun θ=>pow_ne_zero 4 (hD0 θ))
  obtain ⟨K2,hK2⟩:=(isCompact_Icc (a:=-Real.pi) (b:=Real.pi)).exists_bound_of_continuousOn
    hG2c.continuousOn
  obtain ⟨K3,hK3⟩:=(isCompact_Icc (a:=-Real.pi) (b:=Real.pi)).exists_bound_of_continuousOn
    hG3c.continuousOn
  obtain ⟨K,hK0,hKG2,hKG3⟩:∃ K:ℝ,0<=K∧(∀ θ∈Icc (-Real.pi) Real.pi, ‖G2 θ‖ <=K)∧
      (∀ θ∈Icc (-Real.pi) Real.pi, ‖G3 θ‖ <=K):=
    ⟨max (max K2 K3) 0,le_max_right _ _,
      fun θ hθ=>(hK2 θ hθ).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun θ hθ=>(hK3 θ hθ).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  obtain ⟨ρ,hρ⟩:∃ ρ:ℝ,ρ=(1- ‖z‖)/(1+ ‖z‖):=⟨_,rfl⟩
  obtain ⟨R,hR⟩:∃ R:ℝ,R=(1+ ‖z‖)/(1- ‖z‖):=⟨_,rfl⟩
  have hρ0:0<ρ:=by rw [hρ];exact div_pos hz1 (by linarith)
  have hR1:1<=R:=by rw [hR,le_div_iff₀ hz1];linarith
  have hρR:0<2*(ρ+R):=by linarith
  obtain ⟨ε,hε⟩:∃ ε:ℝ,ε=ρ/(2*(ρ+R)):=⟨_,rfl⟩
  have hε0:0<ε:=by rw [hε];exact div_pos hρ0 hρR
  have hεeq:ε*(ρ+R)<=ρ/2:=by
    have h':=hρR.ne'
    have e:ε*(ρ+R)=ρ/2:=by
      rw [hε]
      first | (field_simp;ring) | field_simp | ring
    exact e.le
  have hερ:ε<=ρ/2:=by
    rw [hε,div_le_div_iff₀ hρR (by norm_num)]
    nlinarith
  obtain ⟨c,hc⟩:∃ c:ℝ,c=ε/(1+ ‖z‖)^2:=⟨_,rfl⟩
  have hc0:0<c:=by rw [hc];exact div_pos hε0 (by positivity)
  have hrel:∀ θ,G2 θ=Complex.I*((u θ+conj z)/D θ)*G1 θ:=by
    intro θ
    rw [zQbb,zQba]
    exact zQkt (u θ) (conj z) (D θ)
  have hrre:∀ θ,ρ<=((u θ+conj z)/D θ).re:=by
    intro θ
    have hnu:(u θ).re^2+(u θ).im^2=1:=by
      have:=Complex.normSq_eq_norm_sq (u θ)
      rw [hun,Complex.normSq_apply] at this
      nlinarith [this]
    have hnz:z.re^2+z.im^2= ‖z‖ ^2:=by
      have:=Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at this
      nlinarith [this]
    have hnD:Complex.normSq (D θ)= ‖D θ‖ ^2:=Complex.normSq_eq_norm_sq _
    rw [Complex.div_re,<-add_div]
    have hnum:(u θ+conj z).re*(D θ).re+(u θ+conj z).im*(D θ).im=1- ‖z‖ ^2:=by
      rw [hDθ]
      simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.conj_re,Complex.conj_im]
      nlinarith [hnu,hnz]
    rw [hnum,hnD,hρ,div_le_div_iff₀ (by linarith) (pow_pos (norm_pos_iff.2 (hD0 θ)) 2)]
    have h1:=hDup θ
    have h2: ‖D θ‖ ^2<=(1+ ‖z‖)^2:=pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [mul_le_mul_of_nonneg_left h2 hz1.le]
  have hrn:∀ θ, ‖(u θ+conj z)/D θ‖ <=R:=by
    intro θ
    rw [norm_div,hR,div_le_div_iff₀ (norm_pos_iff.2 (hD0 θ)) hz1]
    have h1: ‖u θ+conj z‖ <=1+ ‖z‖ :=by
      have:=norm_add_le (u θ) (conj z)
      rwa [hun,Complex.norm_conj] at this
    have h2:=zQkd θ
    nlinarith [norm_nonneg (u θ+conj z),mul_le_mul_of_nonneg_right h1 hz1.le,
      mul_le_mul_of_nonneg_left h2 (by positivity:(0:ℝ)<=1+ ‖z‖)]
  have hG1n:∀ θ,1/(1+ ‖z‖)^2<= ‖G1 θ‖ :=by
    intro θ
    rw [zQba]
    simp only [norm_div,norm_mul,Complex.norm_I,one_mul,norm_pow,hun]
    exact one_div_le_one_div_of_le (pow_pos (norm_pos_iff.2 (hD0 θ)) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hDup θ) 2)
  refine ⟨(2/c+2*Real.pi/((⌈8*Real.pi*K/c⌉₊+1:ℕ):ℝ)*K/c^2
      +2*(1+2*Real.pi)/Real.sqrt c)*(((⌈8*Real.pi*K/c⌉₊+1:ℕ):ℝ)
      +2*Real.pi),?_⟩
  intro ξ hξ m
  obtain ⟨N,zQhj⟩:∃ N:ℕ,N=⌈8*Real.pi*K/c⌉₊+1:=⟨_,rfl⟩
  rw [←zQhj]
  have hN:0<N:=by rw [zQhj];exact Nat.succ_pos _
  have hNr:(0:ℝ)<N:=by exact_mod_cast hN
  have hNK:(Real.pi- -Real.pi)/N*K<=c/4:=by
    have h1:8*Real.pi*K/c<=N:=by
      have:=Nat.le_ceil (8*Real.pi*K/c)
      have h2:((⌈8*Real.pi*K/c⌉₊:ℕ):ℝ)<=N:=by
        rw [zQhj];push_cast;linarith
      linarith
    rw [div_le_iff₀ hc0] at h1
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hNr (by norm_num)]
    nlinarith
  have hd0:∀ θ∈Icc (-Real.pi) Real.pi,
      HasDerivAt (fun θ=>(G0 θ*ξ).re) ((G1 θ*ξ).re) θ:=
    fun θ _=>zQ4d ((hG0d θ).mul_const ξ)
  have hd1:∀ θ∈Icc (-Real.pi) Real.pi,
      HasDerivAt (fun θ=>(G1 θ*ξ).re) ((G2 θ*ξ).re) θ:=
    fun θ _=>zQ4d ((hG1d θ).mul_const ξ)
  have hd2:∀ θ∈Icc (-Real.pi) Real.pi,
      HasDerivAt (fun θ=>(G2 θ*ξ).re) ((G3 θ*ξ).re) θ:=
    fun θ _=>zQ4d ((hG2d θ).mul_const ξ)
  have hb2:∀ θ∈Icc (-Real.pi) Real.pi, |(G2 θ*ξ).re| <=K* ‖ξ‖ :=by
    intro θ hθ
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hKG2 θ hθ) (norm_nonneg _)
  have hb3:∀ θ∈Icc (-Real.pi) Real.pi, |(G3 θ*ξ).re| <=K* ‖ξ‖ :=by
    intro θ hθ
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hKG3 θ hθ) (norm_nonneg _)
  have hmax:∀ θ∈Icc (-Real.pi) Real.pi,
      c* ‖ξ‖ <=max |(G1 θ*ξ).re| |(G2 θ*ξ).re| :=by
    intro θ _
    have h:=zQi6 (G1 θ*ξ) ((u θ+conj z)/D θ) hρ0 (hrre θ) (hrn θ) hε0.le hεeq hερ
    rw [hrel θ,mul_assoc]
    refine le_trans ?_ h
    rw [norm_mul,hc]
    have:=hG1n θ
    have hξ0:0<= ‖ξ‖ :=norm_nonneg _
    calc ε/(1+ ‖z‖)^2* ‖ξ‖ =ε*(1/(1+ ‖z‖)^2* ‖ξ‖):=by ring
      _ ≤ ε*(‖G1 θ‖ * ‖ξ‖):=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hξ0) hε0.le
  have hAd:∀ θ∈Icc (-Real.pi) Real.pi,HasDerivAt (fun θ:ℝ=>Complex.exp (m*θ*Complex.I))
      (Complex.exp (m*θ*Complex.I)*(m*Complex.I)) θ:=by
    intro θ _
    have h1:=((((hasDerivAt_id θ).ofReal_comp).const_mul (m:ℂ)).mul_const Complex.I).cexp
    refine h1.congr_deriv ?_
    try simp only [id]
    try push_cast
    ring
  have hA'c:ContinuousOn (fun θ:ℝ=>Complex.exp (m*θ*Complex.I)*(m*Complex.I))
      (Icc (-Real.pi) Real.pi):=
    Continuous.continuousOn (by fun_prop)
  have hAn:∀ θ:ℝ, ‖Complex.exp (m*θ*Complex.I)‖ =1:=by
    intro θ
    rw [Complex.norm_exp]
    simp
  have hA'n:∀ θ:ℝ, ‖Complex.exp (m*θ*Complex.I)*(m*Complex.I)‖ = |(m:ℝ)| :=by
    intro θ
    rw [norm_mul,hAn,one_mul,norm_mul,Complex.norm_I,mul_one]
    simp
  have hpi:-Real.pi<=Real.pi:=by linarith [Real.pi_pos]
  have hosc:=zQi5 N hpi hc0 hξ hN hNK hd0 hd1 hd2 hb3 hb2 hmax hAd hA'c
    (M:=1) (fun θ _=>(hAn θ).le)
  have hGpt:∀ θ:ℝ,(starRingEnd ℂ) (1/(Complex.exp (θ*Complex.I)-z))=G0 θ:=by
    intro θ
    rw [map_div₀,map_one,map_sub,<-Complex.exp_conj,map_mul,Complex.conj_ofReal,
      Complex.conj_I,zQii,zQdc,hu]
    simp only [one_div,mul_neg]
  have zQl7:∫ θ in Set.Ioo (-Real.pi) Real.pi,Complex.exp ((((starRingEnd ℂ)
      (1/(Complex.exp (θ*Complex.I)-z))*ξ).re:ℂ)*Complex.I)*
        Complex.exp (m*θ*Complex.I)
      = ∫ θ in (-Real.pi)..Real.pi,Complex.exp (m*θ*Complex.I)*
          Complex.exp ((((G0 θ*ξ).re:ℝ):ℂ)*Complex.I):=by
    rw [intervalIntegral.integral_of_le hpi,integral_Ioc_eq_integral_Ioo]
    congr 1
    funext θ
    rw [hGpt θ]
    ring
  rw [zQl7]
  refine hosc.trans ?_
  have zQof:∫ θ in (-Real.pi)..Real.pi, ‖Complex.exp (m*θ*Complex.I)*(m*Complex.I)‖
      =2*Real.pi* |(m:ℝ)| :=by
    simp_rw [hA'n]
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [zQof]
  have hrp: ‖ξ‖ ^(-(1:ℝ)/2)=1/Real.sqrt ‖ξ‖ :=by
    rw [neg_div,Real.rpow_neg (norm_nonneg _),<-Real.sqrt_eq_rpow,one_div]
  rw [hrp]
  have hsq:0<Real.sqrt ‖ξ‖ :=Real.sqrt_pos.2 (by linarith)
  have e2:(Real.pi- -Real.pi)/N=2*Real.pi/N:=by ring
  rw [e2]
  have hC0:0<=2/c+2*Real.pi/N*K/c^2+2*(1+2*Real.pi)/Real.sqrt c:=by
    have:=Real.pi_pos
    have:0<Real.sqrt c:=Real.sqrt_pos.2 hc0
    positivity
  have hm0:0<= |(m:ℝ)| :=abs_nonneg _
  have hkey:(N:ℝ)*1+2*Real.pi* |(m:ℝ)| <=((N:ℝ)+2*Real.pi)*(1+ |(m:ℝ)|):=by
    have:=Real.pi_pos
    nlinarith [mul_nonneg hNr.le hm0]
  refine (mul_le_mul_of_nonneg_left hkey (div_nonneg hC0 hsq.le)).trans (le_of_eq ?_)
  ring
end OMA.WDCOsc
end
section
open MeasureTheory Filter Complex OMA.P_arxiv_2409_03687
open OMA.S_arxiv_2409_03687
open scoped Topology
namespace OMA.FIN
noncomputable local instance instMSUZ (n:ℕ):MeasurableSpace (Matrix.unitaryGroup (Fin n) ℂ):=
 borel _
local instance instBSUZ (n:ℕ):BorelSpace (Matrix.unitaryGroup (Fin n) ℂ):=⟨rfl⟩
theorem zQej:OMA.AB.zQ88:=fun n c d hc0 hc hcH hd hcd=>
 OMA.WDCToep.zQfc n c d hc0 hc hcH hd hcd
lemma zQb7 {z:ℂ} (q C:ℝ) (N0:ℕ)
    (h:∀ n≥N0,∀ μ:Measure (Matrix.unitaryGroup (Fin n) ℂ),IsProbabilityMeasure μ->
      μ.IsMulLeftInvariant->
      ∫⁻ U,ENNReal.ofReal (‖deriv (characteristic U) z‖ ^q) ∂μ<=ENNReal.ofReal C):
    zQ5w z q:=by
  refine ⟨max C 0,N0,fun n hn μ hμ zQ8=>?_⟩
  haveI:=hμ
  have zQ28:Measurable fun U:Matrix.unitaryGroup (Fin n) ℂ=> ‖deriv (characteristic U) z‖ ^q:=
    (OMA.PR.zQs z).norm.measurable.pow_const q
  have hle:=h n hn μ hμ zQ8
  have hlt:∫⁻ U,ENNReal.ofReal (‖deriv (characteristic U) z‖ ^q) ∂μ≠⊤:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hint:Integrable (fun U=> ‖deriv (characteristic U) z‖ ^q) μ:=by
    have:=integrable_toReal_of_lintegral_ne_top (Measurable.ennreal_ofReal zQ28).aemeasurable hlt
    refine this.congr (Filter.Eventually.of_forall fun U=>?_)
    simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨hint,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun U=>Real.rpow_nonneg (norm_nonneg _) _)
    zQ28.aestronglyMeasurable]
  calc (∫⁻ U,ENNReal.ofReal (‖deriv (characteristic U) z‖ ^q) ∂μ).toReal
       <=(ENNReal.ofReal C).toReal:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _=max C 0:=ENNReal.toReal_ofReal'
theorem zQle (h5:∀ z:ℂ, ‖z‖ <1->OMA.AB.zQ89 z):
    ∀ z:ℂ, ‖z‖ <1->∀ q:ℝ,-2<q->zQ5w z q:=by
  intro z hz q hq
  rcases le_or_gt 0 q with hq0 | hq0
  · obtain ⟨C,hC⟩:=OMA.AB.zQbx zQej hz ⌈q⌉₊
    refine zQb7 q (1+max C 0) 0 fun n _ μ hμ zQ8=>?_
    haveI:=hμ
    have hqk:q<=((2*(⌈q⌉₊+1):ℕ):ℝ):=by
      have h1:q<=(⌈q⌉₊:ℝ):=Nat.le_ceil q
      have h2:(0:ℝ)<=⌈q⌉₊:=Nat.cast_nonneg _
      push_cast
      linarith
    calc ∫⁻ U,ENNReal.ofReal (‖deriv (characteristic U) z‖ ^q) ∂μ
        ≤ ∫⁻ U,(1+ENNReal.ofReal (‖deriv (characteristic U) z‖ ^
            ((2*(⌈q⌉₊+1):ℕ):ℝ))) ∂μ:=by
          refine lintegral_mono fun U=>?_
          rw [←ENNReal.ofReal_one,<-ENNReal.ofReal_add zero_le_one
            (Real.rpow_nonneg (norm_nonneg _) _)]
          exact ENNReal.ofReal_le_ofReal (OMA.AB.zQb6 (norm_nonneg _) hq0 hqk)
      _ = 1 +∫⁻ U,ENNReal.ofReal (‖deriv (characteristic U) z‖ ^
            ((2*(⌈q⌉₊+1):ℕ):ℝ)) ∂μ:=by
          rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      _<=1+ENNReal.ofReal C:=add_le_add_right (hC n μ hμ zQ8) 1
      _ ≤ ENNReal.ofReal (1+max C 0):=by
          rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _),ENNReal.ofReal_one]
          exact add_le_add_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) 1
  · obtain ⟨C,N0,hC⟩:=OMA.AB.zQbz zQej hz (h5 z hz) (q:=-q) (by linarith)
      (by linarith)
    refine zQb7 q C N0 fun n hn μ hμ zQ8=>?_
    have:=hC n hn μ hμ zQ8
    simpa only [neg_neg] using this
theorem main_of_P5 (h5:∀ z:ℂ, ‖z‖ <1->OMA.AB.zQ89 z):
    ∀ (μ:(n:ℕ)->Measure (UGroup n)),
      (∀ n,IsProbabilityMeasure (μ n))->
      (∀ n,Measure.IsMulLeftInvariant (μ n))->
      ∀ (z s:ℂ), ‖z‖ <1->-1<s.re->
        let t:ℂ:=(‖z‖ :ℂ)^2
        (∀ᶠ n:ℕ in atTop,Integrable (derivativePower z s) (μ n))∧
        Tendsto (fun n:ℕ=>∫ U:UGroup n,derivativePower z s U ∂(μ n)) atTop
          (𝓝 (Complex.exp (-(s^2*t))*Complex.Gamma (s+1)/
            Complex.cpow (1-t) (s^2+2*s)*kummerAtOne (s+1) (s^2*t))):=
  zQi0 (zQle h5)
end OMA.FIN
end
-- Adapted from the Apache-2.0 merged proof proofs/arxiv-2409.03687.lean (credit line kept above).
theorem OMA.solution:OMA.R_arxiv_2409_03687_R1.H2:=by
 have h:type_of% @OMA.S_arxiv_2409_03687.main:=OMA.FIN.main_of_P5 fun z hz=>OMA.WDCOsc.zQd8 z hz
 unfold OMA.R_arxiv_2409_03687_R1.H2
 refine ⟨OMA.WeylU.zQ1v,OMA.WeylU.zQ3c,OMA.WeylU.zQ3o,fun r s a b c _ _=>?_⟩
 have e:‖(r:ℂ)‖=r:=by rw [Complex.norm_real,Real.norm_of_nonneg a]
 have k:=h _ OMA.WeylU.zQ3c OMA.WeylU.zQ3o (r:ℂ) s (by rw [e];exact b) c
 simp only [e] at k
 exact k
