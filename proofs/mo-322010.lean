import OMAStatements.S_mo_322010
import Mathlib

-- Problem: mo-322010
-- Upstream: https://mathoverflow.net/questions/322010
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_322010
open OMA.S_mo_322010

variable {n : ℕ} {d p : ℤ}

def M (n : ℕ) (A : Mat2) : Matrix (Fin 2) (Fin 2) (ZMod n) :=
  !![A.a11, A.a12; A.a21, A.a22]

lemma eqm {A B : Mat2} : MatEqMod n A B ↔ M n A = M n B := by
  simp only [MatEqMod, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  constructor
  · rintro ⟨h,i,j,k⟩
    simp [M,h,i,j,k]
  · intro h
    exact ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
      congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩

lemma mul (A B : Mat2) : M n (matMul A B) = M n A * M n B := by
  simp [M, matMul]

lemma one : M n matId = 1 := by simp [M, matId, Matrix.one_fin_two]

lemma cc (d : ℤ) : matMul (conjMat d) (conjMat d) = matId := by
  simp [matMul, conjMat, matId]

lemma twist (d p a b : ℤ) :
    matMul (matMul (conjMat d) (cartanMat d p a b)) (conjMat d) =
      cartanMat d p (a+d*b) (-b) := by
  simp [matMul, conjMat, cartanMat]
  repeat' first | constructor | ring

lemma prod (d p a b x y : ℤ) :
    matMul (cartanMat d p a b) (cartanMat d p x y) =
      cartanMat d p (a*x-p*b*y) (a*y+b*x+d*b*y) := by
  simp [matMul, cartanMat]
  repeat' first | constructor | ring

lemma test (n : ℕ) (d p a b : ℤ) :
    MatEqMod n (matMul (cartanMat d p a b) (conjMat d))
      (matMul (conjMat d) (cartanMat d p a b)) ↔
      (n : ℤ) ∣ 2*b ∧ (n : ℤ) ∣ d*b := by
  unfold MatEqMod
  dsimp [matMul, cartanMat, conjMat]
  ring_nf
  constructor
  · rintro ⟨_,_,h,k⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    refine ⟨?_,?_,?_,?_⟩
    · exact dvd_neg.mpr k
    · convert dvd_sub (dvd_mul_of_dvd_left h p) (dvd_mul_of_dvd_left k d) using 1 <;> first | rfl | ring
    · exact h
    · exact k

abbrev R (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)

def Shape (d p : ℤ) (X : R n) := ∃ a b, X = M n (cartanMat d p a b)

lemma shape {A : Mat2} (h : InCartan n d p A) : Shape d p (M n A) := by
  obtain ⟨a,b,e,_⟩ := h
  exact ⟨a,b,eqm.mp e⟩

lemma commute {X Y : R n} (h : Shape d p X) (k : Shape d p Y) : Commute X Y := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨x,y,rfl⟩ := k
  change _ * _ = _ * _
  rw [← mul, ← mul, prod, prod, show x*a-p*y*b = a*x-p*b*y by ring,
    show x*b+y*a+d*y*b = a*y+b*x+d*b*y by ring]

lemma square (n : ℕ) (d : ℤ) : M n (conjMat d) * M n (conjMat d) = 1 := by
  rw [← mul, cc, one]

lemma outer {X Y : R n} (h : Shape d p X) (k : Shape d p Y) :
    Shape d p (X * M n (conjMat d) * (Y * M n (conjMat d))) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨x,y,rfl⟩ := k
  rw [mul_assoc, ← mul_assoc (M n (conjMat d)), ← mul, ← mul, twist, ← mul, prod]
  exact ⟨_,_,rfl⟩

lemma criterion (n : ℕ) (d p : ℤ) (G : Mat2 → Prop)
    (hg : IsSubgroupOfNormalizer n d p G)
    (ho : ∃ C, InCartan n d p C ∧ G (matMul C (conjMat d))) :
    IsAbelianMod n G ↔ ∀ a b, G (cartanMat d p a b) → (n : ℤ) ∣ 2*b ∧ (n : ℤ) ∣ d*b := by
  obtain ⟨respect,mem,_,closed,inv⟩ := hg
  constructor
  · intro ab a b hab
    obtain ⟨C,hC,h⟩ := ho
    obtain ⟨B,_,e⟩ := inv _ h
    have t := ab _ _ hab h
    rw [eqm, mul, mul, mul_assoc, one] at e
    rw [eqm, mul, mul, mul, mul, ← mul_assoc, (commute (shape hC)
      (show Shape d p (M n (cartanMat d p a b)) from ⟨_,_,rfl⟩)).eq.symm,
      mul_assoc, mul_assoc] at t
    rw [← test n d p a b, eqm, mul, mul]
    have u := congrArg (fun X => (M n (conjMat d) * M n B) * X) t
    simpa only [← mul_assoc, mul_eq_one_comm.mp e, one_mul] using u
  · intro ht
    have central (A B : Mat2) (ha : G A) (s : Shape d p (M n A)) (hb : G B) :
        Commute (M n A) (M n B) := by
      rcases mem B hb with k | ⟨C,k,e⟩
      · exact commute s (shape k)
      rw [eqm, mul] at e
      rw [e]
      apply (commute s (shape k)).mul_right
      obtain ⟨a,b,f⟩ := s
      have u := (test n d p a b).mpr (ht a b (respect _ _ (eqm.mpr f) ha))
      rw [eqm,mul,mul] at u
      rw [f]
      exact u
    intro A B ha hb
    rw [eqm,mul,mul]
    rcases mem A ha with k | ⟨C,k,e⟩
    · exact central A B ha (shape k) hb
    rcases mem B hb with l | ⟨D,l,f⟩
    · exact (central B A hb (shape l) ha).symm
    rw [eqm,mul] at e f
    have s : Shape d p (M n (matMul B A)) := by
      rw [mul,f,e]
      exact outer (shape l) (shape k)
    have t := (central _ _ (closed B A hb ha) s ha).eq
    obtain ⟨U,_,u⟩ := inv A ha
    rw [eqm,mul,one] at u
    rw [mul] at t
    have v := congrArg (fun X => X * M n U) t.symm
    simpa only [mul_assoc,u,mul_one] using v

lemma chooseA (n : ℕ) (hn : 1 ≤ n) (d p : ℤ) :
    ∃ a : ℤ, IsUnitMod n (matDet (cartanMat d p a 2)) := by
  let F (a : ℕ) := matDet (cartanMat d p a 2)
  have ex (q : ℕ) (hq : q ∈ n.primeFactors) : ∃ a : ℕ, ¬ (q : ℤ) ∣ F a := by
    by_contra! h
    have H : (q : ℤ) ∣ 2 := by
      convert dvd_add (dvd_sub (h 2) (dvd_mul_of_dvd_right (h 1) (2 : ℤ))) (h 0) using 1
      · rfl
      · simp [F,matDet,cartanMat]
        ring
    have hq2 := (Nat.mem_primeFactors.mp hq).1.two_le
    have : q = 2 := by
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) H
      omega
    subst q
    have t := h 1
    simp [F,matDet,cartanMat] at t
  choose! f hf using ex
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset f id n.primeFactors
    (fun i hi => (Nat.mem_primeFactors.mp hi).1.ne_zero)
    (fun i hi j hj hij => (Nat.coprime_primes (Nat.mem_primeFactors.mp hi).1
      (Nat.mem_primeFactors.mp hj).1).mpr hij)
  have cop : IsCoprime (n : ℤ) (F a) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    apply Nat.coprime_of_dvd
    intro q hq hqn hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hq,hqn,by omega⟩
    have e : (a : ZMod q) = ↑(f q) := (ZMod.natCast_eq_natCast_iff ..).mpr (ha q hmem)
    apply hf q hmem
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [F,matDet,cartanMat,e] using hd
  obtain ⟨x,y,h⟩ := cop
  refine ⟨a,y,-x,?_⟩
  change F a * y - 1 = _
  linear_combination h

lemma full (n : ℕ) (d p : ℤ) :
    IsAbelianMod n (InNormalizer n d p) ↔
      ∀ a b, IsUnitMod n (matDet (cartanMat d p a b)) →
        (n : ℤ) ∣ 2*b ∧ (n : ℤ) ∣ d*b := by
  constructor
  · intro h a b u
    apply (test n d p a b).mp
    apply h
    · exact Or.inl ⟨a,b,eqm.mpr rfl,u⟩
    · right
      refine ⟨matId,⟨1,0,?_,?_⟩,?_⟩
      · simp [eqm,M,matId,cartanMat]
      · exact ⟨1,by simp [matDet,cartanMat]⟩
      · rw [eqm,mul,one,one_mul]
  · intro h
    have c {A} (k : InCartan n d p A) : Commute (M n A) (M n (conjMat d)) := by
      obtain ⟨a,b,e,u⟩ := k
      rw [eqm.mp e]
      have t := (test n d p a b).mpr (h a b u)
      rw [eqm,mul,mul] at t
      exact t
    have aux {A B} (k : InCartan n d p A) (l : InNormalizer n d p B) :
        Commute (M n A) (M n B) := by
      rcases l with l | ⟨C,l,e⟩
      · exact commute (shape k) (shape l)
      rw [eqm.mp e,mul]
      exact (commute (shape k) (shape l)).mul_right (c k)
    intro A B k l
    rw [eqm,mul,mul]
    rcases k with k | ⟨C,k,e⟩
    · exact aux k l
    rw [eqm.mp e,mul]
    apply (aux k l).mul_left
    rcases l with l | ⟨D,l,f⟩
    · exact (c l).symm
    rw [eqm.mp f,mul]
    exact (c l).symm.mul_right (Commute.refl _)

lemma oddUnit (x : ℤ) (h : ¬ (2 : ℤ) ∣ x) : IsUnitMod 4 x := by
  obtain ⟨k,e⟩ : ∃ k, x = 2*k+1 := ⟨x/2, by omega⟩
  subst x
  exact ⟨2*k+1,k*k+k,by push_cast; ring⟩

lemma classify (n : ℕ) (d p : ℤ) (hn : 1 ≤ n) (hd : d = 0 ∨ d = 1) :
    IsAbelianMod n (InNormalizer n d p) ↔
      (n = 1 ∨ (n = 2 ∧ (d = 0 ∨ (2 : ℤ) ∣ p))) := by
  rw [full]
  constructor
  · intro h
    obtain ⟨a,u⟩ := chooseA n hn d p
    have t := (h a 2 u).1
    have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 2*2) t
    have upper : n ≤ 4 := by omega
    interval_cases n
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases hd with rfl | rfl
      · exact Or.inl rfl
      right
      by_contra hp
      have v := (h 0 1 ⟨1,by simp [matDet,cartanMat]; omega⟩).2
      norm_num at v
    · norm_num at t
    · have e := (h a 2 u).2
      have : d = 0 := by norm_num at e; omega
      subst d
      obtain ⟨b,hb⟩ : ∃ b, IsUnitMod 4 (matDet (cartanMat 0 p b 1)) := by
        by_cases hp : (2 : ℤ) ∣ p
        · exact ⟨1,oddUnit _ (by simp [matDet,cartanMat]; omega)⟩
        · exact ⟨0,oddUnit _ (by simp [matDet,cartanMat]; omega)⟩
      have v := (h b 1 hb).1
      norm_num at v
  · rintro (rfl | ⟨rfl,hp⟩) a b u
    · simp
    refine ⟨by simp,?_⟩
    rcases hp with rfl | hp
    · simp
    rcases hd with rfl | rfl
    · simp
    simp only [Nat.cast_ofNat,one_mul]
    by_contra hb
    have e : (2 : ℤ) ∣ matDet (cartanMat 1 p a b) := by
      dsimp [matDet,cartanMat]
      apply dvd_sub
      · by_cases ha : (2 : ℤ) ∣ a
        · exact dvd_mul_of_dvd_left ha _
        · exact dvd_mul_of_dvd_right (by omega) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_neg.mpr hp) _) _
    obtain ⟨x,hx⟩ := u
    have w := dvd_mul_of_dvd_left e x
    norm_num at hx
    omega

end OMA.Aux_mo_322010

open OMA.S_mo_322010 OMA.Aux_mo_322010

theorem OMA.solution : type_of% @OMA.S_mo_322010.main := by
  refine ⟨?_,criterion,classify,?_,?_,?_⟩
  · intro n d p
    refine ⟨?_,by rw [cc,eqm],?_,test n d p⟩
    · intro A B h k
      rw [eqm,mul,mul]
      exact commute (shape h) (shape k)
    · intro a b
      rw [twist,eqm]
  · exact (classify 2 0 1 (by decide) (by decide)).mpr (by decide)
  · exact (classify 2 1 2 (by decide) (by decide)).mpr (by decide)
  · rw [classify 2 1 1 (by decide) (by decide)]
    decide
