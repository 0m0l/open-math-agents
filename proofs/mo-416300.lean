import OMAStatements.S_mo_416300

/-!
# Proof of MO-416300: Derived category of dg modules vs. graded modules over a formal dg-algebra
-/

namespace OMA.P_mo_416300

open OMA.S_mo_416300

private lemma ab_add_zero {A : RawAbGrp} (hA : IsAbGrp A) (x : A.car) :
    A.add x A.zero = x := by
  rw [hA.add_comm, hA.zero_add]

private lemma ab_neg_add {A : RawAbGrp} (hA : IsAbGrp A) (x : A.car) :
    A.add (A.neg x) x = A.zero := by
  rw [hA.add_comm, hA.add_neg]

private lemma ab_add_left_cancel {A : RawAbGrp} (hA : IsAbGrp A) {a x y : A.car}
    (h : A.add a x = A.add a y) : x = y := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← hA.add_assoc, ← hA.add_assoc, ab_neg_add hA, hA.zero_add, hA.zero_add] at h1
  exact h1

private lemma ab_neg_unique {A : RawAbGrp} (hA : IsAbGrp A) {x y : A.car}
    (h : A.add x y = A.zero) : y = A.neg x := by
  apply ab_add_left_cancel hA (a := x)
  rw [h, hA.add_neg]

private lemma ab_neg_zero {A : RawAbGrp} (hA : IsAbGrp A) :
    A.neg A.zero = A.zero :=
  (ab_neg_unique hA (hA.zero_add A.zero)).symm

private lemma ab_neg_neg {A : RawAbGrp} (hA : IsAbGrp A) (x : A.car) :
    A.neg (A.neg x) = x :=
  (ab_neg_unique hA (ab_neg_add hA x)).symm

private lemma ab_neg_add_distrib {A : RawAbGrp} (hA : IsAbGrp A) (x y : A.car) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  symm
  apply ab_neg_unique hA
  calc
    A.add (A.add x y) (A.add (A.neg x) (A.neg y))
        = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by
          rw [hA.add_assoc, ← hA.add_assoc y, hA.add_comm y (A.neg x), hA.add_assoc (A.neg x), ← hA.add_assoc]
    _ = A.add A.zero A.zero := by rw [hA.add_neg, hA.add_neg]
    _ = A.zero := hA.zero_add A.zero

private lemma ab_hom_zero {A B : RawAbGrp} (hA : IsAbGrp A) (hB : IsAbGrp B)
    (f : A.car → B.car) (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) :
    f A.zero = B.zero := by
  apply ab_add_left_cancel hB (a := f A.zero)
  rw [← hf, hA.zero_add, ab_add_zero hB]

private lemma ab_hom_neg {A B : RawAbGrp} (hA : IsAbGrp A) (hB : IsAbGrp B)
    (f : A.car → B.car) (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.car) :
    f (A.neg x) = B.neg (f x) := by
  apply ab_neg_unique hB
  rw [← hf, hA.add_neg, ab_hom_zero hA hB f hf]

private lemma signAct_zero {A : RawAbGrp} (hA : IsAbGrp A) (k : Int) :
    signAct A k A.zero = A.zero := by
  unfold signAct
  split
  · rfl
  · exact ab_neg_zero hA

private lemma signAct_add {A : RawAbGrp} (hA : IsAbGrp A) (k : Int) (x y : A.car) :
    signAct A k (A.add x y) = A.add (signAct A k x) (signAct A k y) := by
  unfold signAct
  split
  · rfl
  · exact ab_neg_add_distrib hA x y

private lemma signAct_involutive {A : RawAbGrp} (hA : IsAbGrp A) (k : Int) (x : A.car) :
    signAct A k (signAct A k x) = x := by
  unfold signAct
  split
  · rfl
  · exact ab_neg_neg hA x

private lemma signAct_comm_hom {A B : RawAbGrp} (hA : IsAbGrp A) (hB : IsAbGrp B)
    (f : A.car → B.car) (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y))
    (k : Int) (x : A.car) :
    f (signAct A k x) = signAct B k (f x) := by
  unfold signAct
  split
  · rfl
  · exact ab_hom_neg hA hB f hf x

private lemma signAct_sub_exp {A : RawAbGrp} (hA : IsAbGrp A) (i q : Int) (x : A.car) :
    signAct A i (signAct A (q - i) x) = signAct A q x := by
  unfold signAct
  by_cases hi : i % 2 = 0 <;> by_cases hq : q % 2 = 0
  · have hqi : (q - i) % 2 = 0 := by omega
    simp [hi, hq, hqi]
  · have hqi : (q - i) % 2 ≠ 0 := by omega
    simp [hi, hq, hqi]
  · have hqi : (q - i) % 2 ≠ 0 := by omega
    simp [hi, hq, hqi, ab_neg_neg hA]
  · have hqi : (q - i) % 2 = 0 := by omega
    simp [hi, hq, hqi]

private lemma signAct_sub_one {A : RawAbGrp} (hA : IsAbGrp A) (q : Int) (x : A.car) :
    signAct A (q - 1) x = A.neg (signAct A q x) := by
  unfold signAct
  by_cases hq : q % 2 = 0
  · have hq1 : (q - 1) % 2 ≠ 0 := by omega
    simp [hq, hq1]
  · have hq1 : (q - 1) % 2 = 0 := by omega
    simp [hq, hq1, ab_neg_neg hA]

private lemma signAct_totComp {R : RawGrRing} (M : RawBiGrComplex R) (n k : Int)
    (x : (totComp M n).car) (p q : Int) (hpq : p + q = n) :
    signAct (totComp M n) k x p q hpq = signAct (M.comp p q) k (x p q hpq) := by
  unfold signAct
  split <;> rfl

private lemma tot_act_arg_congr {R : RawGrRing} (M : RawBiGrComplex R)
    {i n p q₁ q₂ q' : Int} (r : (R.deg i).car) (x : ((totMod M).comp n).car)
    (hq : q₁ = q₂) (h1 : i + q₁ = q') (h2 : i + q₂ = q')
    (hpq1 : p + q₁ = n) (hpq2 : p + q₂ = n) :
    M.act i p q₁ q' h1 r (x p q₁ hpq1) = M.act i p q₂ q' h2 r (x p q₂ hpq2) := by
  subst hq
  rfl

private lemma tot_d_arg_congr {R : RawGrRing} (M : RawBiGrComplex R)
    {n p₁ p₂ p' q : Int} (x : ((totMod M).comp n).car)
    (hp : p₁ = p₂) (h1 : p₁ + 1 = p') (h2 : p₂ + 1 = p')
    (hpq1 : p₁ + q = n) (hpq2 : p₂ + q = n) :
    M.d p₁ p' q h1 (x p₁ q hpq1) = M.d p₂ p' q h2 (x p₂ q hpq2) := by
  subst hp
  rfl

private lemma tot_d_signAct_arg_congr {R : RawGrRing} (M : RawBiGrComplex R)
    {n p₁ p₂ p' q : Int} (x : ((totMod M).comp n).car)
    (hp : p₁ = p₂) (h1 : p₁ + 1 = p') (h2 : p₂ + 1 = p')
    (hpq1 : p₁ + q = n) (hpq2 : p₂ + q = n) :
    M.d p₁ p' q h1 (signAct (M.comp p₁ q) q (x p₁ q hpq1)) =
      M.d p₂ p' q h2 (signAct (M.comp p₂ q) q (x p₂ q hpq2)) := by
  subst hp
  rfl

private lemma tot_cast_eq {R : RawGrRing} (M : RawBiGrComplex R)
    {n p p' q q' : Int} (x : ((totMod M).comp n).car)
    (hp : p' = p) (hq : q' = q) (h1 : p' + q' = n) (h2 : p + q = n) :
    hp ▸ hq ▸ x p' q' h1 = x p q h2 := by
  subst hp
  subst hq
  rfl

private lemma tot_dep_cast_eq {α : Int → Type} {n p₁ p₂ q pm : Int}
    (F : ∀ p : Int, p + q = n → α (p - 1))
    (hp : p₁ = p₂) (h1 : p₁ - 1 = pm) (h2 : p₂ - 1 = pm)
    (hpq1 : p₁ + q = n) (hpq2 : p₂ + q = n) :
    h1 ▸ F p₁ hpq1 = h2 ▸ F p₂ hpq2 := by
  subst hp
  rfl

private lemma totMod_isDgMod {R : RawGrRing} (_hR : IsGrRing R)
    (M : RawBiGrComplex R) (hM : IsBiGrComplex M) :
    IsDgMod (totMod M) where
  isAb n :=
    { add_assoc := fun x y z => by
        funext p q hpq
        exact (hM.isAb p q).add_assoc _ _ _
      zero_add := fun x => by
        funext p q hpq
        exact (hM.isAb p q).zero_add _
      add_neg := fun x => by
        funext p q hpq
        exact (hM.isAb p q).add_neg _
      add_comm := fun x y => by
        funext p q hpq
        exact (hM.isAb p q).add_comm _ _ }
  act_add_left i n m h r₁ r₂ x := by
    funext p q hpq
    exact hM.act_add_left i p (q - i) q _ r₁ r₂ _
  act_add_right i n m h r x y := by
    funext p q hpq
    exact hM.act_add_right i p (q - i) q _ r _ _
  act_mul i j ij n jn ijn hij hjn h1 h2 r s x := by
    funext p q hpq
    dsimp only [totMod]
    have hact := hM.act_mul i j ij p (q - ij) (q - i) q hij (by omega) (by omega) (by omega) r s
      (x p (q - ij) (by omega))
    rw [hact]
    congr 1
    exact tot_act_arg_congr M s x (by omega) _ _ _ _
  act_one n h x := by
    funext p q hpq
    dsimp only [totMod]
    rw [tot_act_arg_congr M R.one x (Int.sub_zero q) _ (Int.zero_add q) _ hpq]
    exact hM.act_one p q (Int.zero_add q) (x p q hpq)
  d_add n m h x y := by
    funext p q hpq
    dsimp only [totMod, totComp]
    rw [hM.d_add, signAct_add (hM.isAb p q)]
  d_leibniz i n m n' m' hn hm ha ha' r x := by
    funext p q hpq
    refine Eq.trans ?_ (signAct_totComp M m' i _ p q hpq).symm
    dsimp only [totMod]
    rw [hM.d_act]
    rw [signAct_comm_hom (hM.isAb p (q - i)) (hM.isAb p q)
      (fun z => M.act i p (q - i) q _ r z) (hM.act_add_right i p (q - i) q _ r)]
    rw [signAct_sub_exp (hM.isAb p q) i q]
  d_sq n m k h1 h2 x := by
    funext p q hpq
    dsimp only [totMod, totComp]
    rw [signAct_comm_hom (hM.isAb (p - 1) q) (hM.isAb p q)
      (M.d (p - 1) p q (Int.sub_add_cancel p 1)) (hM.d_add (p - 1) p q _)]
    rw [signAct_involutive (hM.isAb p q)]
    exact hM.d_sq (p - 1 - 1) (p - 1) p q (Int.sub_add_cancel (p - 1) 1) (Int.sub_add_cancel p 1) _

private lemma totMap_isDgHom {R : RawGrRing} {M N : RawBiGrComplex R}
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N)
    (f : BiGrHom M N) (hf : IsBiGrHom f) :
    IsDgHom (totMap f) where
  map_add n x y := by
    funext p q hpq
    exact hf.map_add p q _ _
  map_act i n m h r x := by
    funext p q hpq
    exact hf.map_act i p (q - i) q _ r _
  map_d n m h x := by
    funext p q hpq
    dsimp only [totMap, totMod]
    rw [signAct_comm_hom (hM.isAb p q) (hN.isAb p q) (f.fn p q) (hf.map_add p q)]
    rw [hf.map_d]

private lemma totMap_homotopic {R : RawGrRing} {M N : RawBiGrComplex R}
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N)
    (f g : BiGrHom M N) (hfg : IsBiGrHomotopic f g) :
    IsDgHomotopic (totMap f) (totMap g) := by
  rcases hfg with ⟨h, h_add, h_act, h_eq⟩
  refine ⟨fun n m hn x p q hpq =>
    signAct (N.comp p q) q (h (p + 1) p q rfl (x (p + 1) q (by omega))), ?_, ?_, ?_⟩
  · intro n m hn x y
    funext p q hpq
    dsimp only [totMod, totComp]
    rw [h_add, signAct_add (hN.isAb p q)]
  · intro i n m n' m' hn hn' ha hb r x
    funext p q hpq
    refine Eq.trans ?_ (signAct_totComp N m' i _ p q hpq).symm
    dsimp only [totMod]
    rw [h_act]
    rw [signAct_comm_hom (hN.isAb p (q - i)) (hN.isAb p q)
      (fun z => N.act i p (q - i) q _ r z) (hN.act_add_right i p (q - i) q _ r)]
    rw [signAct_sub_exp (hN.isAb p q) i q]
  · intro n nm np hnm hnp x
    funext p q hpq
    dsimp only [totMod, totComp, totMap]
    rw [signAct_comm_hom (hN.isAb (p - 1) q) (hN.isAb p q)
      (N.d (p - 1) p q (Int.sub_add_cancel p 1)) (hN.d_add (p - 1) p q _)]
    rw [signAct_involutive (hN.isAb p q)]
    rw [signAct_comm_hom (hM.isAb (p + 1) q) (hN.isAb p q)
      (h (p + 1) p q rfl) (h_add (p + 1) p q rfl)]
    rw [signAct_involutive (hN.isAb p q)]
    have hsub : (p - 1) + 1 = p := Int.sub_add_cancel p 1
    have hsub_arg : h ((p - 1) + 1) (p - 1) q rfl (x ((p - 1) + 1) q (by omega)) =
        h p (p - 1) q hsub (x p q hpq) := by
      have aux : ∀ (p₁ p₂ : Int) (hp : p₁ = p₂) (h1 : (p - 1) + 1 = p₁) (h2 : (p - 1) + 1 = p₂)
          (hpq1 : p₁ + q = n) (hpq2 : p₂ + q = n),
          h p₁ (p - 1) q h1 (x p₁ q hpq1) = h p₂ (p - 1) q h2 (x p₂ q hpq2) := by
        intro p₁ p₂ hp h1 h2 hpq1 hpq2; subst hp; rfl
      exact aux ((p - 1) + 1) p hsub rfl hsub _ hpq
    rw [hsub_arg]
    rw [tot_d_arg_congr M x (Int.add_sub_cancel p 1) _ rfl _ hpq]
    exact h_eq p (p - 1) (p + 1) q hsub rfl (x p q hpq)

private def singleTot {R : RawGrRing} (M : RawBiGrComplex R) (p q : Int)
    (x : (M.comp p q).car) : ((totMod M).comp (p + q)).car :=
  fun p' q' _ =>
    if hp : p' = p then
      if hq : q' = q then
        hp ▸ hq ▸ x
      else (M.comp p' q').zero
    else (M.comp p' q').zero

private lemma singleTot_self {R : RawGrRing} (M : RawBiGrComplex R) (p q : Int)
    (x : (M.comp p q).car) (h : p + q = p + q) :
    singleTot M p q x p q h = x := by
  simp [singleTot]

private lemma singleTot_ne {R : RawGrRing} (M : RawBiGrComplex R) (p q p' q' : Int)
    (x : (M.comp p q).car) (h : p' + q' = p + q) (hne : p' ≠ p ∨ q' ≠ q) :
    singleTot M p q x p' q' h = (M.comp p' q').zero := by
  unfold singleTot
  rcases hne with hp | hq
  · simp [hp]
  · by_cases hp : p' = p
    · simp [hp, hq]
    · simp [hp]

private lemma totMod_d_singleTot {R : RawGrRing} (M : RawBiGrComplex R) (hM : IsBiGrComplex M)
    (p pp q : Int) (hpp : p + 1 = pp) (x : (M.comp p q).car) :
    (totMod M).d (p + q) (pp + q) (by omega) (singleTot M p q x) =
      singleTot M pp q (signAct (M.comp pp q) q (M.d p pp q hpp x)) := by
  funext p' q' hp'q'
  dsimp only [totMod]
  by_cases hp' : p' = pp
  · subst hp'
    have hq' : q' = q := by omega
    subst hq'
    rw [singleTot_self]
    congr 1
    rw [tot_d_arg_congr M (singleTot M p q' x) (by omega : p' - 1 = p) _ hpp _ rfl, singleTot_self]
  · rw [singleTot_ne M pp q p' q' _ _ (Or.inl hp')]
    have hne : p' - 1 ≠ p := by omega
    rw [singleTot_ne M p q (p' - 1) q' _ _ (Or.inl hne)]
    rw [ab_hom_zero (hM.isAb (p' - 1) q') (hM.isAb p' q') _ (hM.d_add (p' - 1) p' q' _)]
    exact signAct_zero (hM.isAb p' q') q'

private lemma totMap_singleTot {R : RawGrRing} {M N : RawBiGrComplex R}
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N)
    (f : BiGrHom M N) (hf : IsBiGrHom f) (p q : Int) (x : (M.comp p q).car) :
    (totMap f).fn (p + q) (singleTot M p q x) = singleTot N p q (f.fn p q x) := by
  funext p' q' hp'q'
  dsimp only [totMap]
  by_cases hp' : p' = p
  · subst hp'
    have hq' : q' = q := by omega
    subst hq'
    rw [singleTot_self, singleTot_self]
  · rw [singleTot_ne M p q p' q' _ _ (Or.inl hp'), singleTot_ne N p q p' q' _ _ (Or.inl hp')]
    exact ab_hom_zero (hM.isAb p' q') (hN.isAb p' q') (f.fn p' q') (hf.map_add p' q')

private lemma totMap_isBiGrHom_of_isDgHom {R : RawGrRing} {M N : RawBiGrComplex R}
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N)
    (f : BiGrHom M N) (hf : IsDgHom (totMap f)) :
    IsBiGrHom f where
  map_add p q x y := by
    have h := congrFun (congrFun (congrFun (hf.map_add (p + q) (singleTot M p q x) (singleTot M p q y)) p) q) rfl
    dsimp only [totMap, totMod, totComp] at h
    rw [singleTot_self, singleTot_self] at h
    exact h
  map_act i p q q' hq r x := by
    have h := congrFun (congrFun (congrFun
      (hf.map_act i (p + q) (p + q') (by omega) r (singleTot M p q x)) p) q') rfl
    dsimp only [totMap, totMod] at h
    rw [tot_act_arg_congr M r (singleTot M p q x) (by omega : q' - i = q) _ hq _ rfl, singleTot_self] at h
    rw [tot_act_arg_congr N r (fun p0 q0 h0 => f.fn p0 q0 (singleTot M p q x p0 q0 h0)) (by omega : q' - i = q) _ hq _ rfl] at h
    rw [singleTot_self] at h
    exact h
  map_d p p' q hp x := by
    have h := congrFun (congrFun (congrFun
      (hf.map_d (p + q) (p' + q) (by omega) (singleTot M p q x)) p') q) rfl
    dsimp only [totMap, totMod] at h
    rw [tot_d_arg_congr M (singleTot M p q x) (by omega : p' - 1 = p) _ hp _ rfl, singleTot_self] at h
    rw [tot_d_arg_congr N (fun p0 q0 h0 => f.fn p0 q0 (singleTot M p q x p0 q0 h0)) (by omega : p' - 1 = p) _ hp _ rfl] at h
    rw [singleTot_self] at h
    have hadd : ∀ a b, f.fn p' q ((M.comp p' q).add a b) = (N.comp p' q).add (f.fn p' q a) (f.fn p' q b) := by
      intro a b
      have h' := congrFun (congrFun (congrFun (hf.map_add (p' + q) (singleTot M p' q a) (singleTot M p' q b)) p') q) rfl
      dsimp only [totMap, totMod, totComp] at h'
      rw [singleTot_self, singleTot_self] at h'
      exact h'
    rw [signAct_comm_hom (hM.isAb p' q) (hN.isAb p' q) (f.fn p' q) hadd] at h
    have h2 := congrArg (signAct (N.comp p' q) q) h
    rw [signAct_involutive (hN.isAb p' q), signAct_involutive (hN.isAb p' q)] at h2
    exact h2

private lemma totMap_qiso_iff {R : RawGrRing} {M N : RawBiGrComplex R}
    (hM : IsBiGrComplex M) (hN : IsBiGrComplex N) (f : BiGrHom M N) :
    IsBiGrQuasiIso f ↔ IsDgQuasiIso (totMap f) := by
  constructor
  · rintro ⟨hf, hinj, hsurj⟩
    refine ⟨totMap_isDgHom hM hN f hf, ?_, ?_⟩
    · intro n nm np hnm hnp x hdx ⟨w, hw⟩
      have hex : ∀ (p q : Int) (hpq : p + q = n),
          ∃ u : (M.comp (p - 1) q).car,
            x p q hpq = M.d (p - 1) p q (Int.sub_add_cancel p 1) u := by
        intro p q hpq
        have hdx_pq := congrFun (congrFun (congrFun hdx (p + 1)) q) (by omega)
        dsimp only [totMod, totComp] at hdx_pq
        have hdx_pq' : M.d p (p + 1) q rfl (x p q hpq) = (M.comp (p + 1) q).zero := by
          have h1 := congrArg (signAct (M.comp (p + 1) q) q) hdx_pq
          rw [signAct_involutive (hM.isAb (p + 1) q), signAct_zero (hM.isAb (p + 1) q)] at h1
          rw [tot_d_arg_congr M x (Int.add_sub_cancel p 1) _ rfl _ hpq] at h1
          exact h1
        have hw_pq := congrFun (congrFun (congrFun hw p) q) hpq
        dsimp only [totMap, totMod] at hw_pq
        rw [← signAct_comm_hom (hN.isAb (p - 1) q) (hN.isAb p q)
          (N.d (p - 1) p q (Int.sub_add_cancel p 1)) (hN.d_add (p - 1) p q _)] at hw_pq
        exact hinj p (p - 1) (p + 1) q (Int.sub_add_cancel p 1) rfl (x p q hpq) hdx_pq'
          ⟨signAct (N.comp (p - 1) q) q (w (p - 1) q (by omega)), hw_pq⟩
      refine ⟨fun p' q hp'q =>
        signAct (M.comp p' q) q
          (have hpm : (p' + 1) - 1 = p' := Int.add_sub_cancel p' 1
           hpm ▸ Classical.choose (hex (p' + 1) q (by omega))), ?_⟩
      funext p q hpq
      dsimp only [totMod]
      rw [signAct_comm_hom (hM.isAb (p - 1) q) (hM.isAb p q)
        (M.d (p - 1) p q (Int.sub_add_cancel p 1)) (hM.d_add (p - 1) p q _)]
      rw [signAct_involutive (hM.isAb p q)]
      have hspec := Classical.choose_spec (hex p q hpq)
      have hcast :
          (have hpm : ((p - 1) + 1) - 1 = p - 1 := Int.add_sub_cancel (p - 1) 1
           hpm ▸ Classical.choose (hex ((p - 1) + 1) q (by omega))) =
          Classical.choose (hex p q hpq) :=
        tot_dep_cast_eq (α := fun k => (M.comp k q).car)
          (fun p0 h0 => Classical.choose (hex p0 q h0))
          (Int.sub_add_cancel p 1) (Int.add_sub_cancel (p - 1) 1) rfl _ hpq
      rw [hcast, ← hspec]
    · intro n nm np hnm hnp y hdy
      have hex : ∀ (p q : Int) (hpq : p + q = n),
          ∃ x : (M.comp p q).car, ∃ w : (N.comp (p - 1) q).car,
            M.d p (p + 1) q rfl x = (M.comp (p + 1) q).zero ∧
            (N.comp p q).add (y p q hpq) ((N.comp p q).neg (f.fn p q x)) =
              N.d (p - 1) p q (Int.sub_add_cancel p 1) w := by
        intro p q hpq
        have hdy_pq := congrFun (congrFun (congrFun hdy (p + 1)) q) (by omega)
        dsimp only [totMod, totComp] at hdy_pq
        have hdy_pq' : N.d p (p + 1) q rfl (y p q hpq) = (N.comp (p + 1) q).zero := by
          have h1 := congrArg (signAct (N.comp (p + 1) q) q) hdy_pq
          rw [signAct_involutive (hN.isAb (p + 1) q), signAct_zero (hN.isAb (p + 1) q)] at h1
          rw [tot_d_arg_congr N y (Int.add_sub_cancel p 1) _ rfl _ hpq] at h1
          exact h1
        exact hsurj p (p - 1) (p + 1) q (Int.sub_add_cancel p 1) rfl (y p q hpq) hdy_pq'
      let xTot : ((totMod M).comp n).car :=
        fun p q hpq => Classical.choose (hex p q hpq)
      let wTot : ((totMod N).comp nm).car :=
        fun p' q hp'q =>
          signAct (N.comp p' q) q
            (have hpm : (p' + 1) - 1 = p' := Int.add_sub_cancel p' 1
             hpm ▸ Classical.choose (Classical.choose_spec (hex (p' + 1) q (by omega))))
      refine ⟨xTot, wTot, ?_, ?_⟩
      · funext p q hpq
        dsimp only [totMod, totComp, xTot]
        have hspec := Classical.choose_spec (Classical.choose_spec (hex (p - 1) q (by omega)))
        have hdx0 : M.d (p - 1) p q (Int.sub_add_cancel p 1)
            (Classical.choose (hex (p - 1) q (by omega))) = (M.comp p q).zero := by
          have aux : ∀ (p1 : Int) (hp1 : (p - 1) + 1 = p1),
              M.d (p - 1) p1 q hp1 (Classical.choose (hex (p - 1) q (by omega))) = (M.comp p1 q).zero := by
            intro p1 hp1
            subst hp1
            exact hspec.1
          exact aux p (Int.sub_add_cancel p 1)
        rw [hdx0, signAct_zero (hM.isAb p q)]
      · funext p q hpq
        dsimp only [totMod, totComp, totMap, xTot, wTot]
        rw [signAct_comm_hom (hN.isAb (p - 1) q) (hN.isAb p q)
          (N.d (p - 1) p q (Int.sub_add_cancel p 1)) (hN.d_add (p - 1) p q _)]
        rw [signAct_involutive (hN.isAb p q)]
        have hspec := Classical.choose_spec (Classical.choose_spec (hex p q hpq))
        have hcast :
            (have hpm : ((p - 1) + 1) - 1 = p - 1 := Int.add_sub_cancel (p - 1) 1
             hpm ▸ Classical.choose (Classical.choose_spec (hex ((p - 1) + 1) q (by omega)))) =
            Classical.choose (Classical.choose_spec (hex p q hpq)) :=
          tot_dep_cast_eq (α := fun k => (N.comp k q).car)
            (fun p0 h0 => Classical.choose (Classical.choose_spec (hex p0 q h0)))
            (Int.sub_add_cancel p 1) (Int.add_sub_cancel (p - 1) 1) rfl _ hpq
        rw [hcast]
        exact hspec.2
  · rintro ⟨hf_dg, hinj, hsurj⟩
    have hf : IsBiGrHom f := totMap_isBiGrHom_of_isDgHom hM hN f hf_dg
    refine ⟨hf, ?_, ?_⟩
    · intro p pm pp q hpm hpp x hdx ⟨w, hw⟩
      have hX_dx : (totMod M).d (p + q) (pp + q) (by omega) (singleTot M p q x) =
          ((totMod M).comp (pp + q)).zero := by
        rw [totMod_d_singleTot M hM p pp q hpp x, hdx, signAct_zero (hM.isAb pp q)]
        funext p' q' hp'q'
        by_cases hp' : p' = pp
        · subst hp'
          by_cases hq' : q' = q
          · subst hq'; exact singleTot_self M p' q' _ _
          · exact singleTot_ne M p' q p' q' _ _ (Or.inr hq')
        · exact singleTot_ne M pp q p' q' _ _ (Or.inl hp')
      have hW_eq : (totMap f).fn (p + q) (singleTot M p q x) =
          (totMod N).d (pm + q) (p + q) (by omega)
            (singleTot N pm q (signAct (N.comp pm q) q w)) := by
        rw [totMap_singleTot hM hN f hf p q x]
        rw [totMod_d_singleTot N hN pm p q hpm (signAct (N.comp pm q) q w)]
        rw [signAct_comm_hom (hN.isAb pm q) (hN.isAb p q) (N.d pm p q hpm) (hN.d_add pm p q hpm)]
        rw [signAct_involutive (hN.isAb p q), hw]
      obtain ⟨U, hU⟩ := hinj (p + q) (pm + q) (pp + q) (by omega) (by omega)
        (singleTot M p q x) hX_dx ⟨singleTot N pm q (signAct (N.comp pm q) q w), hW_eq⟩
      have hU_pq := congrFun (congrFun (congrFun hU p) q) rfl
      rw [singleTot_self] at hU_pq
      dsimp only [totMod] at hU_pq
      rw [← signAct_comm_hom (hM.isAb (p - 1) q) (hM.isAb p q)
        (M.d (p - 1) p q (Int.sub_add_cancel p 1)) (hM.d_add (p - 1) p q _)] at hU_pq
      rw [tot_d_signAct_arg_congr M U (by omega : p - 1 = pm) _ hpm _ rfl] at hU_pq
      exact ⟨signAct (M.comp pm q) q (U pm q rfl), hU_pq⟩
    · intro p pm pp q hpm hpp y hdy
      have hY_dy : (totMod N).d (p + q) (pp + q) (by omega) (singleTot N p q y) =
          ((totMod N).comp (pp + q)).zero := by
        rw [totMod_d_singleTot N hN p pp q hpp y, hdy, signAct_zero (hN.isAb pp q)]
        funext p' q' hp'q'
        by_cases hp' : p' = pp
        · subst hp'
          by_cases hq' : q' = q
          · subst hq'; exact singleTot_self N p' q' _ _
          · exact singleTot_ne N p' q p' q' _ _ (Or.inr hq')
        · exact singleTot_ne N pp q p' q' _ _ (Or.inl hp')
      obtain ⟨X, W, hX, hW⟩ := hsurj (p + q) (pm + q) (pp + q) (by omega) (by omega)
        (singleTot N p q y) hY_dy
      have hX_pq := congrFun (congrFun (congrFun hX pp) q) rfl
      dsimp only [totMod, totComp] at hX_pq
      have hX_dx : M.d p pp q hpp (X p q rfl) = (M.comp pp q).zero := by
        have h1 := congrArg (signAct (M.comp pp q) q) hX_pq
        rw [signAct_involutive (hM.isAb pp q), signAct_zero (hM.isAb pp q)] at h1
        rw [tot_d_arg_congr M X (by omega : pp - 1 = p) _ hpp _ rfl] at h1
        exact h1
      have hW_pq := congrFun (congrFun (congrFun hW p) q) rfl
      dsimp only [totMod, totComp, totMap] at hW_pq
      rw [singleTot_self] at hW_pq
      rw [← signAct_comm_hom (hN.isAb (p - 1) q) (hN.isAb p q)
        (N.d (p - 1) p q (Int.sub_add_cancel p 1)) (hN.d_add (p - 1) p q _)] at hW_pq
      rw [tot_d_signAct_arg_congr N W (by omega : p - 1 = pm) _ hpm _ rfl] at hW_pq
      exact ⟨X p q rfl, signAct (N.comp pm q) q (W pm q rfl), hX_dx, hW_pq⟩

private def shearInv {R : RawGrRing} (M : RawBiGrComplex R) :
    DgHom (totMod (shearComplex M)) (totMod M) where
  fn _ x p q hpq :=
    Int.sub_add_cancel p 1 ▸
      Int.add_sub_cancel q 1 ▸
        x (p - 1) (q + 1) (by omega)

private lemma shear_cast_cancel {R : RawGrRing} (M : RawBiGrComplex R)
    {n p p' q q' : Int} (y : ((totMod (shearComplex M)).comp n).car)
    (hp : p' + 1 = p + 1) (hq : q' - 1 = q - 1)
    (h1 : p' + q' = n) (h2 : p + q = n) :
    (hp ▸ hq ▸ (y p' q' h1 : (M.comp (p' + 1) (q' - 1)).car) : (M.comp (p + 1) (q - 1)).car) =
      y p q h2 := by
  have hp' : p' = p := by omega
  have hq' : q' = q := by omega
  subst hp'
  subst hq'
  rfl

private lemma shearIso_isDgIso {R : RawGrRing} (M : RawBiGrComplex R) (hM : IsBiGrComplex M) :
    IsDgIso (shearIso M) := by
  have hIso : IsDgHom (shearIso M) :=
    { map_add := fun n x y => by funext p q hpq; rfl
      map_act := fun i n m h r x => by
        funext p q hpq
        dsimp only [shearIso, totMod, shearComplex, shiftCoh, shiftIntNeg]
        exact tot_act_arg_congr M r x (by omega) _ _ _ _
      map_d := fun n m h x => by
        funext p q hpq
        dsimp only [shearIso, totMod, shearComplex, shiftCoh, shiftIntNeg]
        rw [← signAct_comm_hom (hM.isAb (p + 1) (q - 1)) (hM.isAb (p + 1) (q - 1))
          (M.comp (p + 1) (q - 1)).neg (ab_neg_add_distrib (hM.isAb (p + 1) (q - 1)))]
        rw [signAct_sub_one (hM.isAb (p + 1) (q - 1)) q]
        congr 1
        congr 1
        exact tot_d_arg_congr M x (by omega) _ _ _ _ }
  have hLeft : ∀ (n : Int) (x : ((totMod M).comp n).car),
      (shearInv M).fn n ((shearIso M).fn n x) = x := by
    intro n x
    funext p q hpq
    dsimp only [shearInv, shearIso]
    exact tot_cast_eq M x (Int.sub_add_cancel p 1) (Int.add_sub_cancel q 1) _ hpq
  have hRight : ∀ (n : Int) (y : ((totMod (shearComplex M)).comp n).car),
      (shearIso M).fn n ((shearInv M).fn n y) = y := by
    intro n y
    funext p q hpq
    dsimp only [shearInv, shearIso]
    exact shear_cast_cancel M y (Int.sub_add_cancel (p + 1) 1) (Int.add_sub_cancel (q - 1) 1) _ hpq
  have hInv : IsDgHom (shearInv M) :=
    { map_add := fun n x y => by
        have h := congrArg ((shearInv M).fn n)
          (hIso.map_add n ((shearInv M).fn n x) ((shearInv M).fn n y))
        rw [hRight, hRight, hLeft] at h
        exact h.symm
      map_act := fun i n m h r x => by
        have h1 := congrArg ((shearInv M).fn m)
          (hIso.map_act i n m h r ((shearInv M).fn n x))
        rw [hRight, hLeft] at h1
        exact h1.symm
      map_d := fun n m h x => by
        have h1 := congrArg ((shearInv M).fn m)
          (hIso.map_d n m h ((shearInv M).fn n x))
        rw [hRight, hLeft] at h1
        exact h1.symm }
  exact ⟨hIso, shearInv M, hInv, hLeft, hRight⟩

private lemma prove_part1 : part1_comparison_functor := by
  intro R hR
  refine ⟨fun M hM => totMod_isDgMod hR M hM,
    fun M N f hM hN hf => totMap_isDgHom hM hN f hf,
    fun _ => rfl,
    fun _ _ _ _ _ => rfl,
    fun M N f g hM hN hfg => totMap_homotopic hM hN f g hfg,
    fun M N f hM hN => totMap_qiso_iff hM hN f,
    fun M hM => shearIso_isDgIso M hM⟩

private lemma prove_part2 : part2_fixed_internal_full_faithfulness := by
  intro R M N _hR hM hN hM0 hN0
  constructor
  · intro f₁ f₂ hf
    cases f₁ with | mk fn₁ =>
    cases f₂ with | mk fn₂ =>
    congr 1
    funext p q x
    by_cases hq : q = 0
    · subst hq
      have h := congrFun (congrFun (congrFun (congrArg DgHom.fn hf) (p + 0)) (singleTot M p 0 x)) p
      have h' := congrFun (congrFun h 0) rfl
      dsimp only [totMap] at h'
      rw [singleTot_self] at h'
      exact h'
    · rw [hN0 p q hq (fn₁ p q x), hN0 p q hq (fn₂ p q x)]
  · intro g hg
    let f : BiGrHom M N :=
      ⟨fun p q x =>
        if hq : q = 0 then
          hq ▸ (g.fn (p + 0) (singleTot M p 0 (hq ▸ x)) p 0 rfl)
        else (N.comp p q).zero⟩
    have hXeq : ∀ (n m : Int) (hm : n + 0 = m) (X : ((totMod M).comp m).car),
        X = hm ▸ singleTot M n 0 (X n 0 hm) := by
      intro n m hm X
      subst hm
      dsimp only
      funext p q hpq
      by_cases hq : q = 0
      · subst hq
        have hp : p = n := by omega
        subst hp
        rw [singleTot_self]
      · rw [hM0 p q hq (X p q hpq), singleTot_ne M n 0 p q _ _ (Or.inr hq)]
    have htot : totMap f = g := by
      cases g with | mk gfn =>
      dsimp only [totMap]
      congr 1
      funext n X p q hpq
      by_cases hq : q = 0
      · subst hq
        have hp : p = n := by omega
        subst hp
        dsimp only [f]
        simp only [↓reduceDIte]
        have hX0 : X = (Int.add_zero p) ▸ singleTot M p 0 (X p 0 (Int.add_zero p)) :=
          hXeq p p (Int.add_zero p) X
        have h1 : ∀ (m : Int) (hm : p + 0 = m) (Y : ((totMod M).comp m).car),
            Y = hm ▸ singleTot M p 0 (X p 0 (Int.add_zero p)) →
            gfn (p + 0) (singleTot M p 0 (X p 0 (Int.add_zero p))) p 0 rfl =
              gfn m Y p 0 (hm ▸ rfl) := by
          intro m hm Y hY
          subst hm
          subst hY
          rfl
        exact h1 p (Int.add_zero p) X hX0
      · rw [hN0 p q hq (f.fn p q _), hN0 p q hq (gfn n X p q hpq)]
    have hf : IsBiGrHom f :=
      totMap_isBiGrHom_of_isDgHom hM hN f (htot.symm ▸ hg)
    exact ⟨f, hf, htot⟩

private lemma intAbGrp_isAbGrp : IsAbGrp intAbGrp where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm

private lemma zeroAbGrp_isAbGrp : IsAbGrp zeroAbGrp where
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl
  add_comm _ _ := rfl

private lemma polyMul_zero_left (i j k : Int) (h : i + j = k) (b : (polyGrRing.deg j).car) :
    polyGrRing.mul i j k h (polyGrRing.deg i).zero b = (polyGrRing.deg k).zero := by
  cases i <;> cases j <;> cases k <;> first | exact Int.zero_mul b | rfl

private lemma polyMul_zero_right (i j k : Int) (h : i + j = k) (a : (polyGrRing.deg i).car) :
    polyGrRing.mul i j k h a (polyGrRing.deg j).zero = (polyGrRing.deg k).zero := by
  cases i <;> cases j <;> cases k <;> first | exact Int.mul_zero a | rfl

private lemma polyGrRing_isGrRing : IsGrRing polyGrRing where
  isAb i := by
    cases i with
    | ofNat _ => exact intAbGrp_isAbGrp
    | negSucc _ => exact zeroAbGrp_isAbGrp
  mul_add_left i j k h a₁ a₂ b := by
    cases i <;> cases j <;> cases k <;>
      first | exact Int.add_mul a₁ a₂ b | rfl
  mul_add_right i j k h a b₁ b₂ := by
    cases i <;> cases j <;> cases k <;>
      first | exact Int.mul_add a b₁ b₂ | rfl
  mul_assoc i j k ij jk ijk hij hjk h1 h2 a b c := by
    cases i with
    | negSucc _ =>
      have hL : polyGrRing.mul (Int.negSucc _) j ij hij a b = (polyGrRing.deg ij).zero := by
        cases j <;> cases ij <;> rfl
      rw [hL, polyMul_zero_left]
      cases jk <;> cases ijk <;> rfl
    | ofNat ni =>
      cases j with
      | negSucc _ =>
        have hL : polyGrRing.mul (Int.ofNat ni) (Int.negSucc _) ij hij a b = (polyGrRing.deg ij).zero := by
          cases ij <;> rfl
        have hR : polyGrRing.mul (Int.negSucc _) k jk hjk b c = (polyGrRing.deg jk).zero := by
          cases k <;> cases jk <;> rfl
        rw [hL, hR, polyMul_zero_left, polyMul_zero_right]
      | ofNat nj =>
        cases k with
        | negSucc _ =>
          have hR : polyGrRing.mul (Int.ofNat nj) (Int.negSucc _) jk hjk b c = (polyGrRing.deg jk).zero := by
            cases jk <;> rfl
          rw [hR, polyMul_zero_right]
          cases ij <;> cases ijk <;> rfl
        | ofNat nk =>
          subst hij
          subst hjk
          subst h1
          exact Int.mul_assoc a b c
  one_mul i h a := by
    cases i with
    | ofNat _ => exact Int.one_mul a
    | negSucc _ => rfl
  mul_one i h a := by
    cases i with
    | ofNat _ => exact Int.mul_one a
    | negSucc _ => rfl
  mul_proof_irrel _ _ _ _ _ _ _ := rfl

private lemma augComp_eq_zero_of_ne {p q : Int} (h : ¬ (p = 0 ∧ q = 0))
    (x : (augComp p q).car) : x = (augComp p q).zero := by
  cases p with
  | ofNat np =>
    cases np with
    | zero =>
      cases q with
      | ofNat nq =>
        cases nq with
        | zero => exact False.elim (h ⟨rfl, rfl⟩)
        | succ _ => rfl
      | negSucc _ => rfl
    | succ _ => rfl
  | negSucc _ => rfl

private lemma augMod_act_ne_zero (i p q q' : Int) (hi : i ≠ 0) (h : i + q = q')
    (r : (polyGrRing.deg i).car) (z : (augMod.comp p q).car) :
    augMod.act i p q q' h r z = (augMod.comp p q').zero := by
  cases i with
  | ofNat ni =>
    cases ni with
    | zero => exact False.elim (hi rfl)
    | succ _ => rfl
  | negSucc _ => rfl

private lemma polyGrRing_mul_zero_of_ne {i j : Int} (hij : i + j = 0) (hi : i ≠ 0)
    (r : (polyGrRing.deg i).car) (s : (polyGrRing.deg j).car) :
    polyGrRing.mul i j 0 hij r s = (0 : Int) := by
  cases i with
  | ofNat ni =>
    cases ni with
    | zero => exact False.elim (hi rfl)
    | succ ni =>
      cases j with
      | ofNat nj =>
        change ((ni + 1 : Nat) : Int) + (nj : Int) = 0 at hij
        omega
      | negSucc _ => rfl
  | negSucc _ => rfl

private lemma augMod_isBiGrComplex : IsBiGrComplex augMod where
  isAb p q := by
    cases p with
    | ofNat n =>
      cases n with
      | zero =>
        cases q with
        | ofNat m =>
          cases m with
          | zero => exact intAbGrp_isAbGrp
          | succ _ => exact zeroAbGrp_isAbGrp
        | negSucc _ => exact zeroAbGrp_isAbGrp
      | succ _ => exact zeroAbGrp_isAbGrp
    | negSucc _ => exact zeroAbGrp_isAbGrp
  act_add_left i p q q' h r₁ r₂ x := by
    cases i with
    | ofNat ni =>
      cases ni <;> cases p with
      | ofNat np =>
        cases np <;> cases q with
        | ofNat nq =>
          cases nq <;> cases q' with
          | ofNat nq' => cases nq' <;> first | exact Int.add_mul r₁ r₂ x | rfl
          | negSucc _ => rfl
        | negSucc _ => cases q' with | ofNat nq' => cases nq' <;> rfl | negSucc _ => rfl
      | negSucc _ => rfl
    | negSucc _ =>
      cases p with
      | ofNat np =>
        cases np with
        | zero => cases q' with | ofNat nq' => cases nq' <;> rfl | negSucc _ => rfl
        | succ _ => rfl
      | negSucc _ => rfl
  act_add_right i p q q' h r x y := by
    cases i with
    | ofNat ni =>
      cases ni <;> cases p with
      | ofNat np =>
        cases np <;> cases q with
        | ofNat nq =>
          cases nq <;> cases q' with
          | ofNat nq' => cases nq' <;> first | exact Int.mul_add r x y | rfl
          | negSucc _ => rfl
        | negSucc _ => cases q' with | ofNat nq' => cases nq' <;> rfl | negSucc _ => rfl
      | negSucc _ => rfl
    | negSucc _ =>
      cases p with
      | ofNat np =>
        cases np with
        | zero => cases q' with | ofNat nq' => cases nq' <;> rfl | negSucc _ => rfl
        | succ _ => rfl
      | negSucc _ => rfl
  act_mul i j ij p q jq ijq hij hjq h1 h2 r s x := by
    by_cases hp : p = 0
    · subst hp
      by_cases hijq : ijq = 0
      · subst hijq
        by_cases hi : i = 0
        · subst hi
          have hjij : j = ij := by omega
          subst hjij
          have hjq0 : jq = 0 := by omega
          subst hjq0
          by_cases hj : j = 0
          · subst hj
            have hq0 : q = 0 := by omega
            subst hq0
            exact Int.mul_assoc r s x
          · rw [augMod_act_ne_zero j 0 q 0 hj h1, augMod_act_ne_zero j 0 q 0 hj hjq]
            exact (Int.mul_zero r).symm
        · rw [augMod_act_ne_zero i 0 jq 0 hi h2]
          by_cases hij0 : ij = 0
          · subst hij0
            have hq0 : q = 0 := by omega
            subst hq0
            rw [polyGrRing_mul_zero_of_ne hij hi r s]
            exact Int.zero_mul x
          · exact augMod_act_ne_zero ij 0 q 0 hij0 h1 _ x
      · rw [augComp_eq_zero_of_ne (by omega) (augMod.act ij 0 q ijq h1 _ x)]
        exact (augComp_eq_zero_of_ne (by omega) _).symm
    · rw [augComp_eq_zero_of_ne (by omega) (augMod.act ij p q ijq h1 _ x)]
      exact (augComp_eq_zero_of_ne (by omega) _).symm
  act_one p q h x := by
    cases p with
    | ofNat np =>
      cases np with
      | zero =>
        cases q with
        | ofNat nq =>
          cases nq with
          | zero => exact Int.one_mul x
          | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
    | negSucc _ => rfl
  d_add p p' q h x y := by
    cases p' with
    | ofNat np' =>
      cases np' with
      | zero =>
        cases q with
        | ofNat nq => cases nq <;> rfl
        | negSucc _ => rfl
      | succ _ => rfl
    | negSucc _ => rfl
  d_act i p p' q q' hp hq r x := by
    cases p' with
    | ofNat np' =>
      cases np' with
      | zero =>
        cases q' with
        | ofNat nq' =>
          cases nq' with
          | zero =>
            cases i with
            | ofNat ni =>
              cases ni with
              | zero =>
                cases q with
                | ofNat nq => cases nq <;> first | exact (Int.mul_zero r).symm | rfl
                | negSucc _ => rfl
              | succ _ => rfl
            | negSucc _ => rfl
          | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
    | negSucc _ => rfl
  d_sq p p' p'' q h1 h2 x := rfl

private lemma shiftCoh_isBiGrComplex {R : RawGrRing} (M : RawBiGrComplex R)
    (hM : IsBiGrComplex M) : IsBiGrComplex (shiftCoh M) where
  isAb p q := hM.isAb (p + 1) q
  act_add_left i p q q' h r₁ r₂ x := hM.act_add_left i (p + 1) q q' h r₁ r₂ x
  act_add_right i p q q' h r x y := hM.act_add_right i (p + 1) q q' h r x y
  act_mul i j ij p q jq ijq hij hjq h1 h2 r s x :=
    hM.act_mul i j ij (p + 1) q jq ijq hij hjq h1 h2 r s x
  act_one p q h x := hM.act_one (p + 1) q h x
  d_add p p' q h x y := by
    dsimp only [shiftCoh] at x y ⊢
    rw [hM.d_add, ab_neg_add_distrib (hM.isAb (p' + 1) q)]
  d_act i p p' q q' hp hq r x := by
    dsimp only [shiftCoh] at x ⊢
    rw [hM.d_act]
    symm
    exact ab_hom_neg (hM.isAb (p' + 1) q) (hM.isAb (p' + 1) q')
      (fun z => M.act i (p' + 1) q q' hq r z) (hM.act_add_right i (p' + 1) q q' hq r) _
  d_sq p p' p'' q h1 h2 x := by
    dsimp only [shiftCoh]
    rw [ab_hom_neg (hM.isAb (p' + 1) q) (hM.isAb (p'' + 1) q)
      (M.d (p' + 1) (p'' + 1) q (congrArg (· + 1) h2))
      (hM.d_add (p' + 1) (p'' + 1) q _)]
    rw [ab_neg_neg (hM.isAb (p'' + 1) q)]
    exact hM.d_sq (p + 1) (p' + 1) (p'' + 1) q _ _ x

private lemma shiftIntPos_isBiGrComplex {R : RawGrRing} (M : RawBiGrComplex R)
    (hM : IsBiGrComplex M) : IsBiGrComplex (shiftIntPos M) where
  isAb p q := hM.isAb p (q + 1)
  act_add_left i p q q' _ r₁ r₂ x := hM.act_add_left i p (q + 1) (q' + 1) _ r₁ r₂ x
  act_add_right i p q q' _ r x y := hM.act_add_right i p (q + 1) (q' + 1) _ r x y
  act_mul i j ij p q jq ijq hij _ _ _ r s x :=
    hM.act_mul i j ij p (q + 1) (jq + 1) (ijq + 1) hij _ _ _ r s x
  act_one p q _ x := hM.act_one p (q + 1) _ x
  d_add p p' q h x y := hM.d_add p p' (q + 1) h x y
  d_act i p p' q q' hp _ r x := hM.d_act i p p' (q + 1) (q' + 1) hp _ r x
  d_sq p p' p'' q h1 h2 x := hM.d_sq p p' p'' (q + 1) h1 h2 x

private lemma shiftCoh_aug_m1_0 : (shiftCoh augMod).comp (-1) 0 = intAbGrp := by
  have h : (-1 : Int) + 1 = 0 := by omega
  change augComp ((-1 : Int) + 1) 0 = intAbGrp
  rw [h]
  rfl

private lemma shiftIntPos_aug_0_m1 : (shiftIntPos augMod).comp 0 (-1) = intAbGrp := by
  have h : (-1 : Int) + 1 = 0 := by omega
  change augComp 0 ((-1 : Int) + 1) = intAbGrp
  rw [h]
  rfl

private lemma abGrp_cast_add {A B : RawAbGrp} (h : A = B) (x y : A.car) :
    cast (congrArg RawAbGrp.car h) (A.add x y) =
      B.add (cast (congrArg RawAbGrp.car h) x) (cast (congrArg RawAbGrp.car h) y) := by
  subst h
  rfl

private lemma abGrp_cast_zero {A B : RawAbGrp} (h : A = B) :
    cast (congrArg RawAbGrp.car h) A.zero = B.zero := by
  subst h
  rfl

private lemma abGrp_cast_one_ne_zero {A : RawAbGrp} (h : A = intAbGrp) :
    cast (congrArg RawAbGrp.car h).symm (1 : Int) ≠ A.zero := by
  subst h
  decide

private lemma shiftCoh_aug_act_0 (r : (polyGrRing.deg 0).car) (h : 0 + 0 = 0)
    (z : ((shiftCoh augMod).comp (-1) 0).car) :
    cast (congrArg RawAbGrp.car shiftCoh_aug_m1_0) ((shiftCoh augMod).act 0 (-1) 0 0 h r z) =
      Int.mul r (cast (congrArg RawAbGrp.car shiftCoh_aug_m1_0) z) := by
  have aux : ∀ (p0 : Int) (_hp0 : p0 = 0) (hp1 : augMod.comp p0 0 = intAbGrp) (z : (augMod.comp p0 0).car),
      cast (congrArg RawAbGrp.car hp1) (augMod.act 0 p0 0 0 h r z) =
        Int.mul r (cast (congrArg RawAbGrp.car hp1) z) := by
    intro p0 hp0 hp1 z
    subst hp0
    rfl
  have h0 : augMod.comp ((-1 : Int) + 1) 0 = intAbGrp := shiftCoh_aug_m1_0
  exact aux ((-1 : Int) + 1) (by omega) h0 z

private lemma shiftIntPos_aug_act_0 (r : (polyGrRing.deg 0).car) (h : 0 + (-1 : Int) = -1)
    (z : ((shiftIntPos augMod).comp 0 (-1)).car) :
    cast (congrArg RawAbGrp.car shiftIntPos_aug_0_m1) ((shiftIntPos augMod).act 0 0 (-1) (-1) h r z) =
      Int.mul r (cast (congrArg RawAbGrp.car shiftIntPos_aug_0_m1) z) := by
  have aux : ∀ (q0 : Int) (_hq0 : q0 = 0) (hq1 : augMod.comp 0 q0 = intAbGrp)
      (h' : 0 + q0 = q0) (z : (augMod.comp 0 q0).car),
      cast (congrArg RawAbGrp.car hq1) (augMod.act 0 0 q0 q0 h' r z) =
        Int.mul r (cast (congrArg RawAbGrp.car hq1) z) := by
    intro q0 hq0 hq1 h' z
    subst hq0
    rfl
  have h0 : augMod.comp 0 ((-1 : Int) + 1) = intAbGrp := shiftIntPos_aug_0_m1
  exact aux ((-1 : Int) + 1) (by omega) h0 (by omega) z

private lemma shiftCoh_aug_tot_iso_shiftIntPos :
    ∃ iso : DgHom (totMod (shiftCoh augMod)) (totMod (shiftIntPos augMod)), IsDgIso iso := by
  have hC : ((shiftCoh augMod).comp (-1) 0).car = Int :=
    congrArg RawAbGrp.car shiftCoh_aug_m1_0
  have hI : ((shiftIntPos augMod).comp 0 (-1)).car = Int :=
    congrArg RawAbGrp.car shiftIntPos_aug_0_m1
  let iso : DgHom (totMod (shiftCoh augMod)) (totMod (shiftIntPos augMod)) :=
    ⟨fun _ x p q hpq =>
      if hp : p = 0 then
        if hq : q = -1 then
          hp ▸ hq ▸ cast hI.symm (cast hC (x (-1) 0 (by omega)))
        else ((shiftIntPos augMod).comp p q).zero
      else ((shiftIntPos augMod).comp p q).zero⟩
  let inv : DgHom (totMod (shiftIntPos augMod)) (totMod (shiftCoh augMod)) :=
    ⟨fun _ y p q hpq =>
      if hp : p = -1 then
        if hq : q = 0 then
          hp ▸ hq ▸ cast hC.symm (cast hI (y 0 (-1) (by omega)))
        else ((shiftCoh augMod).comp p q).zero
      else ((shiftCoh augMod).comp p q).zero⟩
  have hIso : IsDgHom iso :=
    { map_add := fun n x y => by
        funext p q hpq
        by_cases hp : p = 0
        · subst hp
          by_cases hq : q = -1
          · subst hq
            dsimp only [iso, totMod, totComp]
            simp only [↓reduceDIte]
            rw [abGrp_cast_add shiftCoh_aug_m1_0, abGrp_cast_add shiftIntPos_aug_0_m1.symm]
          · dsimp only [iso, totMod, totComp]
            simp only [↓reduceDIte, hq]
            exact (augComp_eq_zero_of_ne (by omega) _).symm
        · dsimp only [iso, totMod, totComp]
          simp only [hp, ↓reduceDIte]
          exact (augComp_eq_zero_of_ne (by omega) _).symm
      map_act := fun i n m h r x => by
        funext p q hpq
        by_cases hp : p = 0
        · subst hp
          by_cases hq : q = -1
          · subst hq
            dsimp only [iso, totMod]
            simp only [↓reduceDIte]
            by_cases hi : i = 0
            · subst hi
              have hsub1 : (-1 : Int) - 0 = -1 := rfl
              simp only [hsub1, ↓reduceDIte]
              have h1 := shiftCoh_aug_act_0 r rfl (x (-1) 0 (by omega))
              have h2 := shiftIntPos_aug_act_0 r rfl
                (cast hI.symm (cast hC (x (-1) 0 (by omega))))
              have h2' : cast hI ((shiftIntPos augMod).act 0 0 (-1) (-1) rfl r
                  (cast hI.symm (cast hC (x (-1) 0 (by omega))))) =
                  Int.mul r (cast hC (x (-1) 0 (by omega))) := by
                simpa only [cast_cast, cast_eq] using h2
              have h3 := congrArg (cast hI.symm) (h1.trans h2'.symm)
              have h4 : cast hI.symm (cast hC ((shiftCoh augMod).act 0 (-1) 0 0 rfl r (x (-1) 0 (by omega)))) =
                  (shiftIntPos augMod).act 0 0 (-1) (-1) rfl r (cast hI.symm (cast hC (x (-1) 0 (by omega)))) := by
                simpa only [cast_cast, cast_eq] using h3
              exact h4
            · have hne : (-1 : Int) - i ≠ -1 := by omega
              simp only [hne, ↓reduceDIte]
              have hL : (shiftCoh augMod).act i (-1) (0 - i) 0 (by omega) r
                  (x (-1) (0 - i) (by omega)) = ((shiftCoh augMod).comp (-1) 0).zero :=
                augMod_act_ne_zero i ((-1 : Int) + 1) (0 - i) 0 hi _ r _
              have hR : (shiftIntPos augMod).act i 0 (-1 - i) (-1) (by omega) r
                  ((shiftIntPos augMod).comp 0 (-1 - i)).zero =
                  ((shiftIntPos augMod).comp 0 (-1)).zero :=
                augMod_act_ne_zero i 0 ((-1 - i) + 1) ((-1 : Int) + 1) hi _ r _
              rw [hL, hR, abGrp_cast_zero shiftCoh_aug_m1_0, abGrp_cast_zero shiftIntPos_aug_0_m1.symm]
          · dsimp only [iso, totMod, shiftCoh, shiftIntPos]
            simp only [↓reduceDIte, hq]
            exact (augComp_eq_zero_of_ne (by omega) _).symm
        · dsimp only [iso, totMod, shiftCoh, shiftIntPos]
          simp only [hp, ↓reduceDIte]
          exact (augComp_eq_zero_of_ne (by omega) _).symm
      map_d := fun n m h x => by
        funext p q hpq
        by_cases hp : p = 0
        · subst hp
          by_cases hq : q = -1
          · subst hq
            dsimp only [iso, totMod]
            simp only [↓reduceDIte]
            have hL : (shiftCoh augMod).d (-1 - 1) (-1) 0 (by omega) (x (-1 - 1) 0 (by omega)) =
                ((shiftCoh augMod).comp (-1) 0).zero := by
              change (augMod.comp ((-1 : Int) + 1) 0).neg (augMod.comp ((-1 : Int) + 1) 0).zero =
                (augMod.comp ((-1 : Int) + 1) 0).zero
              exact ab_neg_zero (augMod_isBiGrComplex.isAb ((-1 : Int) + 1) 0)
            have hR : ∀ z, (shiftIntPos augMod).d (0 - 1) 0 (-1) (by omega) z =
                ((shiftIntPos augMod).comp 0 (-1)).zero := fun _ => rfl
            rw [hL, signAct_zero ((shiftCoh_isBiGrComplex augMod augMod_isBiGrComplex).isAb (-1) 0)]
            rw [hR, signAct_zero ((shiftIntPos_isBiGrComplex augMod augMod_isBiGrComplex).isAb 0 (-1))]
            rw [abGrp_cast_zero shiftCoh_aug_m1_0, abGrp_cast_zero shiftIntPos_aug_0_m1.symm]
          · dsimp only [iso, totMod, shiftCoh, shiftIntPos]
            simp only [↓reduceDIte, hq]
            exact (augComp_eq_zero_of_ne (by omega) _).symm
        · dsimp only [iso, totMod, shiftCoh, shiftIntPos]
          simp only [hp, ↓reduceDIte]
          exact (augComp_eq_zero_of_ne (by omega) _).symm }
  have hLeft : ∀ (n : Int) (x : ((totMod (shiftCoh augMod)).comp n).car),
      inv.fn n (iso.fn n x) = x := by
    intro n x
    funext p q hpq
    by_cases hp : p = -1
    · subst hp
      by_cases hq : q = 0
      · subst hq
        dsimp only [inv, iso]
        simp only [↓reduceDIte, cast_cast, cast_eq]
      · dsimp only [inv]
        simp only [↓reduceDIte, hq]
        exact (augComp_eq_zero_of_ne (by omega) _).symm
    · dsimp only [inv]
      simp only [hp, ↓reduceDIte]
      exact (augComp_eq_zero_of_ne (by omega) _).symm
  have hRight : ∀ (n : Int) (y : ((totMod (shiftIntPos augMod)).comp n).car),
      iso.fn n (inv.fn n y) = y := by
    intro n y
    funext p q hpq
    by_cases hp : p = 0
    · subst hp
      by_cases hq : q = -1
      · subst hq
        dsimp only [iso, inv]
        simp only [↓reduceDIte, cast_cast, cast_eq]
      · dsimp only [iso]
        simp only [↓reduceDIte, hq]
        exact (augComp_eq_zero_of_ne (by omega) _).symm
    · dsimp only [iso]
      simp only [hp, ↓reduceDIte]
      exact (augComp_eq_zero_of_ne (by omega) _).symm
  have hInv : IsDgHom inv :=
    { map_add := fun n x y => by
        have h := congrArg (inv.fn n) (hIso.map_add n (inv.fn n x) (inv.fn n y))
        rw [hRight, hRight, hLeft] at h
        exact h.symm
      map_act := fun i n m h r x => by
        have h1 := congrArg (inv.fn m) (hIso.map_act i n m h r (inv.fn n x))
        rw [hRight, hLeft] at h1
        exact h1.symm
      map_d := fun n m h x => by
        have h1 := congrArg (inv.fn m) (hIso.map_d n m h (inv.fn n x))
        rw [hRight, hLeft] at h1
        exact h1.symm }
  exact ⟨iso, hIso, inv, hInv, hLeft, hRight⟩

private lemma no_qiso_roof_shiftCoh_shiftIntPos :
    ¬ ∃ (X : RawBiGrComplex polyGrRing)
        (s : BiGrHom X (shiftCoh augMod))
        (t : BiGrHom X (shiftIntPos augMod)),
        IsBiGrComplex X ∧ IsBiGrQuasiIso s ∧ IsBiGrQuasiIso t := by
  rintro ⟨X, s, t, _hX, ⟨hs_hom, _, hs_surj⟩, ⟨_, ht_inj, _⟩⟩
  let y1 : ((shiftCoh augMod).comp (-1) 0).car :=
    cast (congrArg RawAbGrp.car shiftCoh_aug_m1_0).symm (1 : Int)
  have hdy : (shiftCoh augMod).d (-1) 0 0 rfl y1 = ((shiftCoh augMod).comp 0 0).zero :=
    augComp_eq_zero_of_ne (by omega) _
  obtain ⟨x, w, hdx, hsw⟩ := hs_surj (-1) (-2) 0 0 rfl rfl y1 hdy
  have hsx : s.fn (-1) 0 x = y1 := by
    have h0 : (shiftCoh augMod).d (-2) (-1) 0 rfl w = ((shiftCoh augMod).comp (-1) 0).zero := by
      change (augMod.comp ((-1 : Int) + 1) 0).neg (augMod.comp ((-1 : Int) + 1) 0).zero =
        (augMod.comp ((-1 : Int) + 1) 0).zero
      exact ab_neg_zero (augMod_isBiGrComplex.isAb ((-1 : Int) + 1) 0)
    rw [h0] at hsw
    have hAb := (shiftCoh_isBiGrComplex augMod augMod_isBiGrComplex).isAb (-1) 0
    have h1 := ab_neg_unique hAb hsw
    have h2 := congrArg ((shiftCoh augMod).comp (-1) 0).neg h1
    rw [ab_neg_neg hAb, ab_neg_neg hAb] at h2
    exact h2
  have htx : t.fn (-1) 0 x = (shiftIntPos augMod).d (-2) (-1) 0 rfl
      ((shiftIntPos augMod).comp (-2) 0).zero := by
    rw [augComp_eq_zero_of_ne (by omega) (t.fn (-1) 0 x)]
    exact (augComp_eq_zero_of_ne (by omega) _).symm
  obtain ⟨u, hu⟩ := ht_inj (-1) (-2) 0 0 rfl rfl x hdx
    ⟨((shiftIntPos augMod).comp (-2) 0).zero, htx⟩
  have hsx0 : s.fn (-1) 0 x = ((shiftCoh augMod).comp (-1) 0).zero := by
    rw [hu, hs_hom.map_d]
    change (augMod.comp ((-1 : Int) + 1) 0).neg (augMod.comp ((-1 : Int) + 1) 0).zero =
      (augMod.comp ((-1 : Int) + 1) 0).zero
    exact ab_neg_zero (augMod_isBiGrComplex.isAb ((-1 : Int) + 1) 0)
  exact abGrp_cast_one_ne_zero shiftCoh_aug_m1_0 (hsx.symm.trans hsx0)

private lemma prove_part3 : part3_non_inclusion_witness :=
  ⟨polyGrRing_isGrRing,
   augMod_isBiGrComplex,
   shiftCoh_isBiGrComplex augMod augMod_isBiGrComplex,
   shiftIntPos_isBiGrComplex augMod augMod_isBiGrComplex,
   shiftCoh_aug_tot_iso_shiftIntPos,
   no_qiso_roof_shiftCoh_shiftIntPos⟩

end OMA.P_mo_416300

theorem OMA.solution : type_of% @OMA.S_mo_416300.main :=
  ⟨OMA.P_mo_416300.prove_part1, OMA.P_mo_416300.prove_part2, OMA.P_mo_416300.prove_part3⟩
