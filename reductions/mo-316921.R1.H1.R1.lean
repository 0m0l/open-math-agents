import OMAReductions.R_mo_316921_R1

/-! Weighted transversals for Sun's power-ordering problem. The Vandermonde
permanent test over a field is classical (Tao and Vu, Additive Combinatorics,
Lemma 9.18). We use both orientations and arbitrary monomial columns over
the entire cyclic exponent ring, including rings with zero divisors. -/

namespace OMA.R_mo_316921_R1_H1_R1

open Matrix Equiv

private def altMat {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) R := fun i j => x i ^ e j

/-- Summing over all matchings factors the alternating and symmetric parts. -/
private theorem sum_det {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) (e : Fin n → ℕ) :
    (∑ s : Perm (Fin n), (altMat (fun i => x i * y (s i)) e).det) =
    (altMat x e).det * (altMat y e).permanent := by
  classical
  simp only [det_apply', altMat, mul_pow, Finset.prod_mul_distrib, Matrix.permanent]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [← mul_assoc, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight t) (fun q : Perm (Fin n) => ∏ i, y (q i) ^ e i)

private theorem test {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) (e : Fin n → ℕ)
    (h : (altMat x e).det * (altMat y e).permanent ≠ 0) :
    ∃ s : Perm (Fin n), Function.Injective (fun i => x i * y (s i)) := by
  classical
  rw [← sum_det] at h
  by_contra! bad
  apply h
  apply Finset.sum_eq_zero
  intro s _
  have b := bad s
  unfold Function.Injective at b
  push Not at b
  obtain ⟨i,j,hij,ne⟩ := b
  apply Matrix.det_zero_of_row_eq ne
  exact funext fun k => congrArg (fun z : R => z ^ e k) hij

private theorem either_test {n : ℕ} {R : Type*} [CommRing R] (x y : Fin n → R) (e : Fin n → ℕ)
    (h : (altMat x e).det * (altMat y e).permanent ≠ 0 ∨
         (altMat y e).det * (altMat x e).permanent ≠ 0) :
    ∃ s : Perm (Fin n), Function.Injective (fun i => x i * y (s i)) := by
  rcases h with h | h
  · exact test x y e h
  obtain ⟨s,hs⟩ := test y x e h
  refine ⟨s.symm, ?_⟩
  intro i j hij
  apply s.symm.injective
  apply hs
  simpa only [s.apply_symm_apply, mul_comm] using hij


/-- The alternating sum over omitted rows allows kernel evaluation with
2^n subsets instead of n! permutation records (Ryser's formula). -/
private theorem ryser {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.permanent = ∑ S : Finset (Fin n), (-1:R)^S.card *
      ∏ j, ∑ i : Fin n, if i ∈ S then 0 else M i j := by
  classical
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  let weight (f : Fin n → Fin n) := ∏ j, M (f j) j
  have term (f : Fin n → Fin n) :
      (∑ S : Finset (Fin n), (-1:R)^S.card *
        ∏ j, (if f j ∈ S then 0 else M (f j) j)) =
      if Function.Bijective f then weight f else 0 := by
    let T := (Finset.univ.image f)ᶜ
    have one (S : Finset (Fin n)) :
        (-1:R)^S.card * (∏ j, (if f j ∈ S then 0 else M (f j) j)) =
        if S ∈ T.powerset then (-1:R)^S.card * weight f else 0 := by
      by_cases h : ∃ j, f j ∈ S
      · obtain ⟨j,hj⟩ := h
        have hno : S ∉ T.powerset := by
          intro h
          have ht := Finset.mem_powerset.mp h hj
          simp [T] at ht
        rw [if_neg hno, Finset.prod_eq_zero (f := fun k => if f k ∈ S then (0:R) else M (f k) k) (Finset.mem_univ j) (if_pos hj), mul_zero]
      · push Not at h
        have hsub : S ∈ T.powerset := by
          apply Finset.mem_powerset.mpr
          intro x hx
          simp only [T, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          rintro j rfl
          exact h j hx
        simp [h, hsub, weight]
    simp_rw [one]
    rw [Fintype.sum_ite_mem, ← Finset.sum_mul]
    have signs : (∑ S ∈ T.powerset, (-1:R)^S.card) = ∏ _i ∈ T, (1+(-1:R)) := by
      simp only [Finset.prod_one_add, Finset.prod_const]
    rw [signs]
    by_cases hf : Function.Bijective f
    · have hT : T = ∅ := by
        ext i
        obtain ⟨j,rfl⟩ := hf.surjective i
        simp [T]
      rw [if_pos hf,hT]; simp
    · have notonto : ¬ Function.Surjective f :=
        fun h => hf ⟨(Finite.injective_iff_surjective).2 h,h⟩
      unfold Function.Surjective at notonto
      push Not at notonto
      obtain ⟨i,hi⟩ := notonto
      have mem : i ∈ T := by simpa [T] using hi
      rw [if_neg hf, Finset.prod_eq_zero (f := fun _ => (1+(-1:R))) mem (by simp), zero_mul]
  simp_rw [term]
  rw [Matrix.permanent, ← Finset.sum_filter]
  apply Finset.sum_bij (fun (s : Perm (Fin n)) _ => (s : Fin n → Fin n))
  · intro s _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.bijective⟩
  · intro s _ r _ h; exact Equiv.ext (congrFun h)
  · intro f hf; exact ⟨Equiv.ofBijective f (Finset.mem_filter.mp hf).2,Finset.mem_univ _,rfl⟩
  · intro s _; rfl

private def numeric (t : ℕ) : ℤ := ∑ S : Finset (Fin 8), (-1:ℤ)^S.card *
  ∏ j : Fin 8, ∑ i : Fin 8, if i ∈ S then 0 else ((i.val+1:ℕ):ℤ)^(t*j.val)

private theorem numeric_cast (p t : ℕ) :
    (altMat (fun i : Fin 8 => ((i.val+1 : ℕ) : ZMod p)) (fun j => t*j.val)).permanent =
      (numeric t : ZMod p) := by
  rw [ryser]
  simp only [numeric, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_prod, apply_ite (fun x : ℤ => (x : ZMod p)), Int.cast_zero, Int.cast_natCast, altMat]

private theorem field_power {p t : ℕ} [Fact p.Prime] (ht : 0<t)
    (hc : (p-1).Coprime t) : Function.Injective (fun x : ZMod p => x^t) := by
  intro x y he
  change x^t=y^t at he
  by_cases hx : x=0
  · subst x; rw [zero_pow ht.ne'] at he; exact (eq_zero_of_pow_eq_zero he.symm).symm
  by_cases hy : y=0
  · subst y; rw [zero_pow ht.ne'] at he; exact eq_zero_of_pow_eq_zero he
  let a := Units.mk0 x hx
  let b := Units.mk0 y hy
  have co : (Nat.card (ZMod p)ˣ).Coprime t := by
    rwa [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]
  have eq : a^t=b^t := Units.ext he
  exact congrArg Units.val ((powCoprime (G := (ZMod p)ˣ) co).injective eq)

private theorem field_test_eight {p t : ℕ} [Fact p.Prime] (ht : 0<t) (hc : (p-1).Coprime t)
    (h : (numeric t : ZMod p) ≠ 0) (y : Fin 8 → ZMod p) (hy : Function.Injective y) :
    ∃ s : Perm (Fin 8), Function.Injective (fun i => ((i.val+1:ℕ):ZMod p) * y (s i)) := by
  apply either_test _ _ (fun j => t*j.val)
  right
  apply mul_ne_zero _ ((numeric_cast p t).symm ▸ h)
  have matrix : altMat y (fun j => t*j.val) = Matrix.vandermonde (fun i => (y i)^t) := by
    ext i j; simp only [altMat,Matrix.vandermonde_apply,pow_mul]
  rw [matrix,Matrix.det_vandermonde_ne_zero_iff]
  exact (field_power ht hc).comp hy

set_option maxRecDepth 20000 in
private theorem constant1 : numeric 1 = 280486193644638162542592 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem constant3 : numeric 3 = 41676068070696749687159625724399022048233071570061075340247171072 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem constant5 : numeric 5 = 28820482991981619811311253783659721827830677601041625987418216002913402816355355241460003006475951576973312 := by decide +kernel

set_option maxRecDepth 20000 in
private theorem constant7 : numeric 7 = 31429394082738776798898594287907767933386905008857272172409773740417336047373082905391178434109865407499009728066798562114259257307179031090641764352 := by decide +kernel

/-- The exceptional prime divisors of the ordinary permanent are all covered
by power maps that permute the residue field. -/
private theorem eight_parameters (p : ℕ) (hp : p.Prime) (large : 9<p) :
    ∃ t, 0<t ∧ (p-1).Coprime t ∧ (numeric t : ZMod p) ≠ 0 := by
  by_cases ok : (numeric 1 : ZMod p) ≠ 0
  · exact ⟨1,by decide,Nat.coprime_one_right _,ok⟩
  have dv : p ∣ 2^13*3^4*7*11*17*61*3257*4271*380557 := by
    have h : ((280486193644638162542592 : ℕ) : ZMod p) = 0 := by
      simpa only [constant1,Int.cast_ofNat,Nat.cast_ofNat] using not_ne_iff.mp ok
    exact (ZMod.natCast_eq_zero_iff _ _).mp h
  simp only [hp.dvd_mul] at dv
  have eq {q : ℕ} (hq : q.Prime) (h : p ∣ q) := (Nat.dvd_prime_two_le hq hp.two_le).mp h
  rcases dv with (((((((a|b)|c)|d)|e)|f)|g)|h)|i
  · have := eq (by decide : Nat.Prime 2) (hp.dvd_of_dvd_pow a); omega
  · have := eq (by decide : Nat.Prime 3) (hp.dvd_of_dvd_pow b); omega
  · have := eq (by decide : Nat.Prime 7) c; omega
  · obtain rfl := eq (by decide : Nat.Prime 11) d
    exact ⟨3,by decide,by decide,by rw [constant3]; decide +kernel⟩
  · obtain rfl := eq (by decide : Nat.Prime 17) e
    exact ⟨3,by decide,by decide,by rw [constant3]; decide +kernel⟩
  · obtain rfl := eq (by decide : Nat.Prime 61) f
    exact ⟨7,by decide,by decide,by rw [constant7]; decide +kernel⟩
  · obtain rfl := eq (by norm_num : Nat.Prime 3257) g
    exact ⟨3,by decide,by decide,by rw [constant3]; decide +kernel⟩
  · obtain rfl := eq (by norm_num : Nat.Prime 4271) h
    exact ⟨3,by decide,by decide,by rw [constant3]; decide +kernel⟩
  · obtain rfl := eq (by norm_num : Nat.Prime 380557) i
    exact ⟨5,by decide,by decide,by rw [constant5]; decide +kernel⟩

/-- All eight-element inputs of prime order under Sun's size assumption. -/
theorem eight_prime (p : ℕ) (hp : p.Prime) (large : 9<p) (y : Fin 8 → ZMod p)
    (hy : Function.Injective y) :
    ∃ s : Perm (Fin 8), Function.Injective (fun i => ((i.val+1:ℕ):ZMod p) * y (s i)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht,hc,h⟩ := eight_parameters p hp large
  exact field_test_eight ht hc h y hy

private def Success {M n : ℕ} (y : Fin n → ZMod M) :=
  ∃ s : Perm (Fin n), Function.Injective (fun i => ((i.val+1 : ℕ): ZMod M) * y (s i))

private theorem eight_of_eq {n p : ℕ} (hn : n=8) (hp : p.Prime) (large : n+1<p)
    (y : Fin n → ZMod p) (hy : Function.Injective y) : Success y := by
  subst n
  exact eight_prime p hp large y hy

private def Blocked {M n : ℕ} (y : Fin n → ZMod M) :=
  ∀ e : Fin n → ℕ, let A := altMat (fun i : Fin n => ((i.val+1 : ℕ): ZMod M)) e
                    let B := altMat y e
                    A.det * B.permanent = 0 ∧ B.det * A.permanent = 0

private theorem obstruction {M n : ℕ} {y : Fin n → ZMod M} (h : ¬ Success y) : Blocked y := by
  intro e
  constructor
  · by_contra ne; exact h (either_test _ y e (Or.inl ne))
  · by_contra ne; exact h (either_test _ y e (Or.inr ne))

private theorem project {M n q : ℕ} (d : q ∣ M) (y : Fin n → ZMod M) :
    Success (fun i => ZMod.castHom d (ZMod q) (y i)) → Success y := by
  rintro ⟨s,h⟩
  refine ⟨s,fun i j he => h ?_⟩
  simpa only [map_mul,map_natCast] using congrArg (ZMod.castHom d (ZMod q)) he

private theorem constant_mod {n p : ℕ} (hp : p.Prime) (large : n+1<p)
    {y : Fin n → ZMod p} {v : ZMod p} (hv : v ≠ 0) (hy : ∀ i, y i=v) : Success y := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨1,fun i j he => Fin.ext ?_⟩
  simp only [Perm.one_apply,hy,mul_left_inj' hv] at he
  have vals := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega),
      ZMod.val_natCast_of_lt (by have := j.isLt; omega)] at vals
  omega
/-- The remaining prime fields have size of the input different from eight
and both alternant tests vanish for all exponent vectors. -/
def H1 : Prop := ∀ n M : ℕ, 7≤n → n≠8 → M.Prime → n+1<M → M<n^n →
    ∀ y : Fin n → ZMod M, Function.Injective y → (∀ e : Fin n → ℕ,
      let W : Matrix (Fin n) (Fin n) (ZMod M) := fun i j => ((i.val+1 : ℕ): ZMod M)^e j
      let B : Matrix (Fin n) (Fin n) (ZMod M) := fun i j => y i ^ e j
      W.det * B.permanent = 0 ∧ B.det * W.permanent = 0) →
    ∃ s : Equiv.Perm (Fin n), Function.Injective (fun i => ((i.val+1:ℕ):ZMod M) * y (s i))

/-- In a composite obstruction no prime factor separates an eight-point input
and no prime factor puts the entire input in one nonzero residue class. -/
def H2 : Prop := ∀ n M : ℕ, 7≤n → 1<M → ¬M.Prime → n+1<M.minFac → M≤n^n → M.minFac<n^n →
    ∀ y : Fin n → ZMod M, Function.Injective y → (∀ e : Fin n → ℕ,
      let W : Matrix (Fin n) (Fin n) (ZMod M) := fun i j => ((i.val+1 : ℕ): ZMod M)^e j
      let B : Matrix (Fin n) (Fin n) (ZMod M) := fun i j => y i ^ e j
      W.det * B.permanent = 0 ∧ B.det * W.permanent = 0) →
    (∀ p : ℕ, ∀ _hp : p.Prime, ∀ d : p ∣ M,
      let z := fun i => ZMod.castHom d (ZMod p) (y i)
      (n = 8 → ¬ Function.Injective z) ∧ (∀ v : ZMod p, v≠0 → ¬ ∀ i, z i=v)) →
    ∃ s : Equiv.Perm (Fin n), Function.Injective (fun i => ((i.val+1:ℕ):ZMod M) * y (s i))

theorem main : H1 → H2 → OMA.R_mo_316921_R1.H1 := by
  classical
  intro first second G _ _ cyc big A size small bound low
  let M := Nat.card G
  have card : M=Fintype.card G := Nat.card_eq_fintype_card
  rw [← card] at big small bound low
  let e := A.equivFin.symm
  let z := (zmodCyclicMulEquiv cyc).symm
  let y (i : Fin A.card) := (z ((e i).val)).toAdd
  have inj : Function.Injective y := fun _ _ h => e.injective (Subtype.ext (z.injective h))
  suffices suc : Success y by
    obtain ⟨s,hs⟩ := suc
    refine ⟨fun i => (e (s i)).val,Subtype.val_injective.comp (e.injective.comp s.injective),?_,?_⟩
    · ext x
      constructor
      · rintro ⟨i,rfl⟩; exact (e (s i)).property
      · intro hx; exact ⟨s.symm (e.symm ⟨x,hx⟩),by simp⟩
    · intro i j eq
      apply hs
      simpa only [map_pow,toAdd_pow,nsmul_eq_mul] using
        congrArg (fun x : G => (z x).toAdd) eq
  by_contra fail
  apply fail
  by_cases prime : M.Prime
  · rw [Nat.Prime.minFac_eq prime] at small low
    by_cases eight : A.card=8
    · exact eight_of_eq eight prime small y inj
    exact first A.card M size eight prime small low y inj (obstruction fail)
  · apply second A.card M size big prime small bound low y inj (obstruction fail)
    intro p hp d
    let r := ZMod.castHom d (ZMod p)
    have large : A.card+1<p := lt_of_lt_of_le small (Nat.minFac_le_of_dvd hp.two_le d)
    have no : ¬ Success (fun i => r (y i)) := fun h => fail (project d y h)
    constructor
    · intro eight h
      apply no
      exact eight_of_eq eight hp large _ h
    · intro v hv h
      exact no (constant_mod hp large hv h)

end OMA.R_mo_316921_R1_H1_R1
