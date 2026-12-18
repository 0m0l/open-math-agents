import OMAStatements.S_mo_396352

namespace OMA.S_mo_396352
open Matrix

private def fromTables (f g : Fin 6 → Fin 6) (h : ∀ i, g (f i) = i) (h' : ∀ i, f (g i) = i) :
    Equiv.Perm (Fin 6) := ⟨f,g,h,h'⟩

private def perms : Fin 4 → Equiv.Perm (Fin 6) := ![
  fromTables ![0,3,2,5,4,1] ![0,5,2,1,4,3] (by decide) (by decide),
  fromTables ![3,0,5,2,1,4] ![1,4,3,0,5,2] (by decide) (by decide),
  fromTables ![4,5,0,1,2,3] ![2,3,4,5,0,1] (by decide) (by decide),
  fromTables ![5,4,1,0,3,2] ![3,2,5,4,1,0] (by decide) (by decide)]

private lemma six : ∃ (p : Fin 4 → Equiv.Perm (Fin 6)) (w : Fin 4 → ℝ),
      Function.Injective p ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧ (mix p w)^2 = uniform 6 := by
  let w : Fin 4 → ℝ := ![1/3,1/3,1/6,1/6]
  refine ⟨perms,w,?_,?_,?_,?_⟩
  · have h : Function.Injective (fun i : Fin 4 => (perms i 0, perms i 1)) := by decide
    exact fun i j hij => h (congrArg (fun σ : Equiv.Perm (Fin 6) => (σ 0, σ 1)) hij)
  · intro i
    fin_cases i <;> norm_num [w]
  · norm_num [w,Fin.sum_univ_succ]
  · let K : Mat 6 := !![2,0,0,2,1,1; 2,0,0,2,1,1; 1,1,2,0,0,2;
                          1,1,2,0,0,2; 0,2,1,1,2,0; 0,2,1,1,2,0]
    have hK : mix perms w = (1/6:ℝ) • K := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [K, mix, w, perms, fromTables, Fin.sum_univ_succ, Equiv.Perm.permMatrix,
          PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.smul_apply, Fin.ext_iff]
    rw [hK,smul_pow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, uniform, sq, mul_apply, Fin.sum_univ_succ, Matrix.smul_apply]

private lemma two (n k : ℕ) (hn : 2≤n) (hk : 0<k) (p q : Equiv.Perm (Fin n)) (a : ℝ)
    (_ha : 0≤a) (_hb : a≤1) (h : (a • p.permMatrix ℝ + (1-a) • q.permMatrix ℝ)^k = uniform n) :
    a=1/2 ∧ n ∣ 2^k := by
  let A := a • p.permMatrix ℝ + (1-a) • q.permMatrix ℝ
  change A^k=uniform n at h
  have hz : (uniform n).det=0 := det_zero_of_row_eq (i := (⟨0,by omega⟩ : Fin n))
    (j := ⟨1,by omega⟩) (by simp) rfl
  have hdet : A.det=0 := by
    have e := congrArg Matrix.det h
    rw [det_pow,hz] at e
    exact (pow_eq_zero_iff hk.ne').mp e
  obtain ⟨v,hv,hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  change (a • p.permMatrix ℝ + (1-a) • q.permMatrix ℝ) *ᵥ v = 0 at hker
  rw [add_mulVec,smul_mulVec,smul_mulVec,permMatrix_mulVec,permMatrix_mulVec] at hker
  have hv' : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨b,hb'⟩ := hv'
  let S := ∑ i, (v i)^2
  have hS : 0<S := Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨b,Finset.mem_univ _,sq_pos_of_ne_zero hb'⟩
  have point (i : Fin n) : a^2*(v (p i))^2=(1-a)^2*(v (q i))^2 := by
    have e := congrFun hker i
    change a*v (p i)+(1-a)*v (q i)=0 at e
    calc _ = (a*v (p i))^2 := by ring
         _ = (-(1-a)*v (q i))^2 := by rw [show a*v (p i)= -(1-a)*v (q i) by linarith]
         _ = _ := by ring
  have ee := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => point i)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Equiv.sum_comp p (fun i => (v i)^2), Equiv.sum_comp q (fun i => (v i)^2)] at ee
  change a^2*S=(1-a)^2*S at ee
  have he := mul_right_cancel₀ hS.ne' ee
  have hw : a=1/2 := by nlinarith
  refine ⟨hw,?_⟩
  -- Once the weights coincide, scaling by two gives a matrix over the naturals.
  let U := p.permMatrix ℕ + q.permMatrix ℕ
  let f := (Nat.castRingHom ℝ).mapMatrix (m := Fin n)
  have hu : f U = (2:ℝ) • A := by
    ext i j
    simp [f,U,A,hw, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,Equiv.toPEquiv_apply]
    split_ifs <;> norm_num
  have hh : f (U^k)=(2:ℝ)^k • uniform n := by rw [map_pow,hu,smul_pow,h]
  let i : Fin n := ⟨0,by omega⟩
  have e := congrFun (congrFun hh i) i
  change ((U^k) i i : ℝ)=(2:ℝ)^k*(n:ℝ)⁻¹ at e
  have hn' : (n:ℝ)≠0 := by positivity
  refine ⟨(U^k) i i,?_⟩
  exact_mod_cast (show (2:ℝ)^k=(n:ℝ)*((U^k) i i : ℝ) by rw [e]; field_simp)

end OMA.S_mo_396352

namespace OMA.S_mo_396352
open Finset Matrix

private lemma no_three_draws (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (f : Fin 3 × Fin 3 → Fin 6)
    (hm : ∀ y, ∑ u ∈ univ.filter (fun u => f u = y), w u.1 * w u.2 = 1/6) : False := by
  let B (y : Fin 6) := univ.filter (fun u => f u = y)
  have memB (y) (u) : u ∈ B y ↔ f u = y := by simp [B]
  change ∀ y, ∑ u ∈ B y, w u.1*w u.2=1/6 at hm
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image univ w (by simp)
  let M := w a
  have leM (i) : w i ≤ M := ha i (mem_univ _)
  have hM : 0<M := by
    have h0 := leM 0
    have h1 := leM 1
    have h2 := leM 2
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at hs
    simp at hs
    linarith
  have budget : ∑ y, (B y).card = 9 := by
    simpa [B] using sum_card_fiberwise_eq_card_filter (univ : Finset (Fin 3 × Fin 3)) (univ : Finset (Fin 6)) f
  have nz (y) : 1 ≤ (B y).card := by
    by_contra! h
    have hy : B y = ∅ := card_eq_zero.mp (by omega)
    have e := hm y
    rw [hy,sum_empty] at e
    norm_num at e
  have sq_le : M*M ≤ 1/6 := by
    rw [← hm (f (a,a))]
    exact single_le_sum (fun u _ => mul_nonneg (hw u.1) (hw u.2)) ((memB _ (a,a)).mpr rfl)
  -- A singleton fiber has mass 1/6, the largest possible product of two weights.
  have single_heavy {y : Fin 6} (h : (B y).card = 1) :
      ∃ u, f u = y ∧ w u.1=M ∧ w u.2=M ∧ M*M=1/6 := by
    obtain ⟨u,hu⟩ := card_eq_one.mp h
    have e := hm y
    rw [hu,sum_singleton] at e
    have le := mul_le_mul (leM u.1) (leM u.2) (hw _) hM.le
    have eq : M*M=1/6 := le_antisymm sq_le (e ▸ le)
    have h₁ : w u.1=M := by
      by_contra! hne
      have hh := calc w u.1*w u.2 ≤ w u.1*M := mul_le_mul_of_nonneg_left (leM _) (hw _)
                      _ < M*M := mul_lt_mul_of_pos_right (lt_of_le_of_ne (leM _) hne) hM
      linarith
    have h₂ : w u.2=M := by rw [h₁,←eq] at e; exact mul_left_cancel₀ hM.ne' e
    exact ⟨u,(memB _ _).mp (by simp [hu]),h₁,h₂,eq⟩
  -- Nine ordered draws cannot give at least two outcomes to each of five other fibers.
  have extra : ∃ y : Fin 6, y≠f (a,a) ∧ (B y).card=1 := by
    by_contra! h
    have lower (y : Fin 6) : (if y=f (a,a) then 1 else 2) ≤ (B y).card := by
      split_ifs with he
      · exact nz _
      · have hh := h y he
        have := nz y
        omega
    have e := Finset.sum_le_sum (s := univ) (fun y _ => lower y)
    rw [budget] at e
    have count : ∀ z : Fin 6, (∑ y : Fin 6, (if y=z then 1 else 2 : ℕ))=11 := by decide
    rw [count] at e
    omega
  obtain ⟨y,hy,hy'⟩ := extra
  obtain ⟨u,hu,hu₁,hu₂,eq⟩:=single_heavy hy'
  obtain ⟨b,hab,hb⟩ : ∃ b, a ≠ b ∧ w b=M := by
    by_cases h : a=u.1
    · refine ⟨u.2,?_,hu₂⟩
      intro h'
      have : u=(a,a) := Prod.ext h.symm h'.symm
      exact hy (hu ▸ congrArg f this)
    · exact ⟨u.1,h,hu₁⟩
  obtain ⟨c,hca,hcb⟩ : ∃ c : Fin 3, c≠a ∧ c≠b := by
    revert hab
    fin_cases a <;> fin_cases b <;> decide
  have cases3 (i : Fin 3) : i=a ∨ i=b ∨ i=c := by
    exact (by decide : ∀ a b c i : Fin 3, a ≠ b → c ≠ a → c ≠ b → i=a ∨ i=b ∨ i=c) a b c i hab hca hcb
  have hc : w c=1-2*M := by
    have eu : univ = {a,b,c} := by ext i; simp [cases3]
    rw [eu] at hs
    simp [hab,hca.symm,hcb.symm,hb,show w a=M from rfl] at hs
    linarith
  -- Outside these five destinations, every contributing word uses one of the two
  -- maximum-weight letters and the unique remaining letter.
  let exceptional : Finset (Fin 6) := {f (a,a), f (a,b), f (b,a), f (b,b), f (c,c)}
  have exc_card : exceptional.card ≤ 5 := by
    dsimp [exceptional]
    grw [card_insert_le,card_insert_le,card_insert_le,card_insert_le]
    simp
  obtain ⟨z,hz⟩ : ∃ z : Fin 6, z ∉ exceptional := by
    by_contra! he
    have : exceptional = univ := eq_univ_iff_forall.mpr he
    simp [this] at exc_card
  have weights (v) (hv : v ∈ B z) : w v.1*w v.2=M*w c := by
    have hnot : f v ∉ exceptional := (memB _ _).mp hv ▸ hz
    rcases v with ⟨i,j⟩
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      simp_all [exceptional,mul_comm] <;> exact Or.inl rfl
  have ee := (sum_congr rfl weights).symm.trans (hm z)
  simp only [sum_const, nsmul_eq_mul] at ee
  let D := (B z).card
  have hD : D≤9 := (card_le_univ _).trans (by decide)
  change (D:ℝ)*(M*w c)=1/6 at ee
  rw [hc] at ee
  -- The number of contributions would have to solve 6D² = (2D + 1)².
  have rel : (6*(D:ℝ))*M=2*(D:ℝ)+1 := by nlinarith [congrArg (fun v : ℝ => (D:ℝ)*v) eq]
  have alg := congrArg (fun v : ℝ => v^2) rel
  change ((6*(D:ℝ))*M)^2=(2*(D:ℝ)+1)^2 at alg
  have impossible : 6*(D:ℝ)^2=(2*(D:ℝ)+1)^2 := by
    rw [←alg]
    nlinarith [congrArg (fun v : ℝ => (D:ℝ)^2*v) eq]
  interval_cases D <;> norm_num at impossible

end OMA.S_mo_396352

namespace OMA.S_mo_396352
open Matrix Finset

private lemma three_impossible (p : Fin 3 → Equiv.Perm (Fin 6)) (w : Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : (mix p w)^2 ≠ uniform 6 := by
  intro h
  apply no_three_draws w hw hs (fun u => p u.2 (p u.1 0))
  intro y
  have e := congrFun (congrFun h (0 : Fin 6)) y
  change ((mix p w)^2) 0 y = (6:ℝ)⁻¹ at e
  rw [pow_two,mix,Finset.sum_mul] at e
  simp_rw [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,← Matrix.permMatrix_mul] at e
  rw [← one_div] at e
  convert e using 1
  simp [-Matrix.permMatrix_mul, Finset.sum_filter, Fintype.sum_prod_type, Matrix.sum_apply, Matrix.smul_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

end OMA.S_mo_396352

theorem OMA.solution : type_of% @OMA.S_mo_396352.main :=
  ⟨OMA.S_mo_396352.six, OMA.S_mo_396352.three_impossible, OMA.S_mo_396352.two⟩
