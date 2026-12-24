import OMAStatements.S_mo_416300
import Mathlib

-- Problem: mo-416300
-- Upstream: https://mathoverflow.net/questions/416300
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_416300
open OMA.S_mo_416300

abbrev grp {A : RawAbGrp} (h : IsAbGrp A) : AddCommGroup A.car :=
  letI : Add A.car := ⟨A.add⟩
  letI : Neg A.car := ⟨A.neg⟩
  letI : Zero A.car := ⟨A.zero⟩
  { AddGroup.ofLeftAxioms h.add_assoc h.zero_add
      (fun a => (h.add_comm _ _).trans (h.add_neg a)) with
    add_comm := h.add_comm }

def addHom {A B : RawAbGrp} (ha : IsAbGrp A) (hb : IsAbGrp B)
    (f : A.car → B.car) (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) :
    letI := grp ha; letI := grp hb; A.car →+ B.car := by
  letI := grp ha
  letI := grp hb
  exact AddMonoidHom.mk' f hf

theorem fzero {A B : RawAbGrp} (ha : IsAbGrp A) (hb : IsAbGrp B)
    (f : A.car → B.car) (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) :
    f A.zero = B.zero := by
  let := grp ha
  let := grp hb
  exact (addHom ha hb f hf).map_zero

theorem fneg {A B : RawAbGrp} (ha : IsAbGrp A) (hb : IsAbGrp B)
    (f : A.car → B.car) (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (x : A.car) :
    f (A.neg x) = B.neg (f x) := by
  let := grp ha
  let := grp hb
  exact (addHom ha hb f hf).map_neg x

theorem negneg {A : RawAbGrp} (ha : IsAbGrp A) (x : A.car) : A.neg (A.neg x) = x := by
  let := grp ha
  exact neg_neg x

theorem negzero {A : RawAbGrp} (ha : IsAbGrp A) : A.neg A.zero = A.zero := by
  let := grp ha
  exact neg_zero

theorem sign_add {A : RawAbGrp} (ha : IsAbGrp A) (k : Int) (x y : A.car) :
    signAct A k (A.add x y) = A.add (signAct A k x) (signAct A k y) := by
  unfold signAct
  split
  · rfl
  · let := grp ha
    exact neg_add x y

theorem sign_zero {A : RawAbGrp} (ha : IsAbGrp A) (k : Int) :
    signAct A k A.zero = A.zero := by
  unfold signAct
  split
  · rfl
  · exact negzero ha

theorem sign_sign {A : RawAbGrp} (ha : IsAbGrp A) (i j : Int) (x : A.car) :
    signAct A i (signAct A j x) = signAct A (i+j) x := by
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · simp [signAct, hi, hj, show (i+j)%2=0 by omega]
  · simp [signAct, hi, hj, show (i+j)%2≠0 by omega]
  · simp [signAct, hi, hj, show (i+j)%2≠0 by omega]
  · simp [signAct, hi, hj, show (i+j)%2=0 by omega, negneg ha]

theorem sign_self {A : RawAbGrp} (ha : IsAbGrp A) (i : Int) (x : A.car) :
    signAct A i (signAct A i x) = x := by
  rw [sign_sign ha]
  simp [signAct, show (i+i)%2=0 by omega]

theorem fsign {A B : RawAbGrp} (ha : IsAbGrp A) (hb : IsAbGrp B)
    (f : A.car → B.car) (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (k : Int) (x : A.car) :
    f (signAct A k x) = signAct B k (f x) := by
  unfold signAct
  split
  · rfl
  · exact fneg ha hb f hf x

theorem totAb {R : RawGrRing} {M : RawBiGrComplex R} (hm : IsBiGrComplex M) (n : Int) :
    IsAbGrp (totComp M n) := by
  constructor
  · intro x y z; funext p q h; exact (hm.isAb p q).add_assoc _ _ _
  · intro x; funext p q h; exact (hm.isAb p q).zero_add _
  · intro x; funext p q h; exact (hm.isAb p q).add_neg _
  · intro x y; funext p q h; exact (hm.isAb p q).add_comm _ _

theorem totSign {R : RawGrRing} {M : RawBiGrComplex R} (n k : Int)
    (x : (totComp M n).car) (p q : Int) (h : p+q=n) :
    signAct (totComp M n) k x p q h = signAct (M.comp p q) k (x p q h) := by
  unfold signAct
  split <;> rfl

theorem totValid {R : RawGrRing} {M : RawBiGrComplex R} (hm : IsBiGrComplex M) :
    IsDgMod (totMod M) := by
  constructor
  · exact totAb hm
  · intro i n m h r s x
    funext p q hpq
    exact hm.act_add_left .. 
  · intro i n m h r x y
    funext p q hpq
    exact hm.act_add_right ..
  · intro i j ij n jn ijn hij hjn h1 h2 r s x
    subst ij
    funext p q hpq
    simp only [totMod]
    have aux (a : Int) (ha : i + j + a = q) (hx : p + a = n)
        (he : a = q - i - j) :
        M.act (i+j) p a q ha (R.mul i j (i+j) rfl r s) (x p a hx) =
        M.act i p (q-i) q (by omega) r (M.act j p (q-i-j) (q-i) (by omega) s
          (x p (q-i-j) (by omega))) := by
      subst a
      exact hm.act_mul ..
    exact aux _ _ _ (by omega)
  · intro n h x
    funext p q hpq
    simp only [totMod]
    have aux (a : Int) (ha : 0 + a = q) (hx : p + a = n) (he : a = q) :
        M.act 0 p a q ha R.one (x p a hx) = x p q hpq := by
      subst a
      exact hm.act_one ..
    exact aux _ _ _ (by omega)
  · intro n m h x y
    funext p q hpq
    simp only [totMod, totComp]
    rw [hm.d_add, sign_add (hm.isAb _ _)]
  · intro i n m n' m' hn hmo ha ha' r x
    funext p q hpq
    simp only [totMod]
    erw [totSign, hm.d_act]
    erw [fsign (hm.isAb _ _) (hm.isAb _ _) _ (hm.act_add_right _ _ _ _ _ _)]
    rw [sign_sign (hm.isAb _ _)]
    have he : i + (q-i) = q := by omega
    rw [he]
  · intro n m k h1 h2 x
    funext p q hpq
    simp only [totMod, totComp]
    rw [fsign (hm.isAb _ _) (hm.isAb _ _) _ (hm.d_add _ _ _ _), sign_self (hm.isAb _ _)]
    rw [hm.d_sq]

end OMA.Aux_mo_416300

namespace OMA.Aux_mo_416300
open OMA.S_mo_416300

theorem tot_d_coord {R : RawGrRing} (M : RawBiGrComplex R) (n m p p' q : Int)
    (hn : n+1=m) (hp : p+1=p') (h : p+q=n) (h' : p'+q=m)
    (x : (totComp M n).car) :
    (totMod M).d n m hn x p' q h' = signAct (M.comp p' q) q (M.d p p' q hp (x p q h)) := by
  have aux (a : Int) (ha : a+1=p') (hx : a+q=n) :
      signAct (M.comp p' q) q (M.d a p' q ha (x a q hx)) =
      signAct (M.comp p' q) q (M.d p p' q hp (x p q h)) := by
    have : a = p := by omega
    subst a
    rfl
  exact aux _ _ _

theorem tot_act_coord {R : RawGrRing} (M : RawBiGrComplex R) (i n m p q q' : Int)
    (hn : i+n=m) (hq : i+q=q') (h : p+q=n) (h' : p+q'=m)
    (r : (R.deg i).car) (x : (totComp M n).car) :
    (totMod M).act i n m hn r x p q' h' = M.act i p q q' hq r (x p q h) := by
  have aux (a : Int) (ha : i+a=q') (hx : p+a=n) :
      M.act i p a q' ha r (x p a hx) = M.act i p q q' hq r (x p q h) := by
    have : a = q := by omega
    subst a
    rfl
  exact aux _ _ _

theorem totHom {R : RawGrRing} {M N : RawBiGrComplex R} {f : BiGrHom M N}
    (hm : IsBiGrComplex M) (hn : IsBiGrComplex N) (hf : IsBiGrHom f) :
    IsDgHom (totMap f) := by
  constructor
  · intro n x y; funext p q hpq; exact hf.map_add ..
  · intro i n m h r x; funext p q hpq; exact hf.map_act ..
  · intro n m h x; funext p q hpq
    simp only [totMap, totMod]
    rw [fsign (hm.isAb _ _) (hn.isAb _ _) _ (hf.map_add _ _), hf.map_d]

def emb {R : RawGrRing} (M : RawBiGrComplex R) (p q n : Int) (h : p+q=n)
    (x : (M.comp p q).car) : (totComp M n).car :=
  fun a b hab => if hb : b=q then
    have ha : a=p := by omega
    ha.symm ▸ hb.symm ▸ x
  else (M.comp a b).zero

theorem emb_eq {R : RawGrRing} {M : RawBiGrComplex R} {p q n : Int} (h : p+q=n)
    (x : (M.comp p q).car) : emb M p q n h x p q h = x := by
  simp [emb]

theorem emb_ne {R : RawGrRing} {M : RawBiGrComplex R} {p q n a b : Int} (h : p+q=n)
    (x : (M.comp p q).car) (hab : a+b=n) (hb : b≠q) :
    emb M p q n h x a b hab = (M.comp a b).zero := by
  simp [emb, hb]

theorem emb_d {R : RawGrRing} {M : RawBiGrComplex R} (hm : IsBiGrComplex M)
    (p p' q n n' : Int) (hp : p+1=p') (hn : n+1=n') (h : p+q=n) (h' : p'+q=n')
    (x : (M.comp p q).car) :
    (totMod M).d n n' hn (emb M p q n h x) =
      emb M p' q n' h' (signAct (M.comp p' q) q (M.d p p' q hp x)) := by
  funext a b hab
  erw [tot_d_coord M n n' (a-1) a b hn (by omega) (by omega) hab]
  by_cases hb : b=q
  · subst b
    have : a=p' := by omega
    subst a
    rw [emb_eq]
    have aux (c : Int) (hc : c+1=p') (hh : c+q=n) :
        signAct (M.comp p' q) q (M.d c p' q hc (emb M p q n h x c q hh)) =
        signAct (M.comp p' q) q (M.d p p' q hp x) := by
      have : c=p := by omega
      subst c
      rw [emb_eq]
    exact aux _ _ _
  · rw [emb_ne h x _ hb, emb_ne h' _ _ hb,
      fzero (hm.isAb _ _) (hm.isAb _ _) _ (hm.d_add _ _ _ _), sign_zero (hm.isAb _ _)]

theorem emb_zero {R : RawGrRing} {M : RawBiGrComplex R} (p q n : Int) (h : p+q=n) :
    emb M p q n h (M.comp p q).zero = (totComp M n).zero := by
  funext a b hab
  by_cases hb : b=q
  · subst b
    have : a=p := by omega
    subst a
    exact emb_eq h _
  · exact emb_ne h _ hab hb

theorem emb_map {R : RawGrRing} {M N : RawBiGrComplex R} {f : BiGrHom M N}
    (hm : IsBiGrComplex M) (hn : IsBiGrComplex N) (ha : ∀ p q x y,
      f.fn p q ((M.comp p q).add x y) = (N.comp p q).add (f.fn p q x) (f.fn p q y))
    (p q n : Int) (h : p+q=n) (x : (M.comp p q).car) :
    (totMap f).fn n (emb M p q n h x) = emb N p q n h (f.fn p q x) := by
  funext a b hab
  change f.fn a b (emb M p q n h x a b hab) = _
  by_cases hb : b=q
  · subst b
    have : a=p := by omega
    subst a
    rw [emb_eq, emb_eq]
  · rw [emb_ne h x _ hb, emb_ne h _ _ hb, fzero (hm.isAb _ _) (hn.isAb _ _) _ (ha _ _)]

end OMA.Aux_mo_416300

namespace OMA.Aux_mo_416300
open OMA.S_mo_416300

theorem reflectHom {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N)
    (hm : IsBiGrComplex M) (hn : IsBiGrComplex N) (hf : IsDgHom (totMap f)) :
    IsBiGrHom f := by
  have fmap (p q n : Int) (hp : p+q=n) (x : (M.comp p q).car) :
      (totMap f).fn n (emb M p q n hp x) p q hp = f.fn p q x := by
    change f.fn p q (emb M p q n hp x p q hp) = _
    rw [emb_eq]
  have hfa (p q : Int) (x y : (M.comp p q).car) :
      f.fn p q ((M.comp p q).add x y) = (N.comp p q).add (f.fn p q x) (f.fn p q y) := by
    have h := congrFun (congrFun (congrFun (hf.map_add (p+q) (emb M p q _ rfl x)
      (emb M p q _ rfl y)) p) q) rfl
    change f.fn p q ((M.comp p q).add (emb M p q _ rfl x p q rfl) (emb M p q _ rfl y p q rfl)) = _ at h
    rw [emb_eq, emb_eq] at h
    exact h.trans (congrArg₂ (N.comp p q).add (fmap p q _ rfl x) (fmap p q _ rfl y))
  refine ⟨hfa, ?_, ?_⟩
  · intro i p q q' hh r x
    have h := congrFun (congrFun (congrFun (hf.map_act i (p+q) (p+q') (by omega) r
      (emb M p q _ rfl x)) p) q') rfl
    change f.fn p q' ((totMod M).act _ _ _ _ r (emb M p q _ rfl x) p q' rfl) = _ at h
    erw [tot_act_coord M i (p+q) (p+q') p q q' (by omega) hh rfl rfl, emb_eq,
      tot_act_coord N i (p+q) (p+q') p q q' (by omega) hh rfl rfl, fmap] at h
    exact h
  · intro p p' q hp x
    have h := congrFun (congrFun (congrFun (hf.map_d (p+q) (p'+q) (by omega)
      (emb M p q _ rfl x)) p') q) rfl
    change f.fn p' q ((totMod M).d _ _ _ (emb M p q _ rfl x) p' q rfl) = _ at h
    erw [tot_d_coord M (p+q) (p'+q) p p' q (by omega) hp rfl rfl, emb_eq,
      tot_d_coord N (p+q) (p'+q) p p' q (by omega) hp rfl rfl, fmap,
      fsign (hm.isAb _ _) (hn.isAb _ _) _ (hfa _ _)] at h
    have hh := congrArg (signAct (N.comp p' q) q) h
    simpa only [sign_self (hn.isAb _ _)] using hh

theorem totQI {R : RawGrRing} {M N : RawBiGrComplex R} (f : BiGrHom M N)
    (hm : IsBiGrComplex M) (hn : IsBiGrComplex N) :
    IsBiGrQuasiIso f ↔ IsDgQuasiIso (totMap f) := by
  classical
  constructor
  · rintro ⟨hf, hinj, hsur⟩
    refine ⟨totHom hm hn hf, ?_, ?_⟩
    · rintro n nm np hnm hnp x hx ⟨w, hw⟩
      have aux (p pm q : Int) (hpm : pm+1=p) (hp : p+q=n) :
          ∃ u : (M.comp pm q).car,
            x p q hp = M.d pm p q hpm u := by
        have hz := congrFun (congrFun (congrFun hx (p+1)) q) (show p+1+q=np by omega)
        erw [tot_d_coord M n np p (p+1) q hnp rfl hp] at hz
        change _ = (M.comp (p+1) q).zero at hz
        have hz' := congrArg (signAct (M.comp (p+1) q) q) hz
        rw [sign_self (hm.isAb _ _), sign_zero (hm.isAb _ _)] at hz'
        have hww := congrFun (congrFun (congrFun hw p) q) hp
        erw [tot_d_coord N nm n pm p q hnm (by omega) (by omega) hp] at hww
        refine hinj p pm (p+1) q hpm rfl _ hz' ⟨signAct (N.comp pm q) q (w pm q (by omega)), ?_⟩
        rw [fsign (hn.isAb _ _) (hn.isAb _ _) _ (hn.d_add _ _ _ _)]
        exact hww
      let u : (totComp M nm).car := fun p q hp =>
        signAct (M.comp p q) q (Classical.choose (aux (p+1) p q rfl (by omega)))
      refine ⟨u, ?_⟩
      funext p q hp
      erw [tot_d_coord M nm n (p-1) p q hnm (by omega) (by omega) hp]
      have aux' (a : Int) (ha : a+1=p) (hh : a+q=nm) :
          x p q hp = signAct (M.comp p q) q (M.d a p q ha (u a q hh)) := by
        subst p
        dsimp only [u]
        rw [fsign (hm.isAb _ _) (hm.isAb _ _) _ (hm.d_add _ _ _ _), sign_self (hm.isAb _ _)]
        exact Classical.choose_spec (aux (a+1) a q rfl (by omega))
      exact aux' _ (by omega) (by omega)
    · intro n nm np hnm hnp y hy
      have aux (p q : Int) (hp : p+q=n) :
          ∃ x : (M.comp p q).car, ∃ w : (N.comp (p-1) q).car,
            M.d p (p+1) q rfl x = (M.comp (p+1) q).zero ∧
            (N.comp p q).add (y p q hp) ((N.comp p q).neg (f.fn p q x)) =
              N.d (p-1) p q (by omega) w := by
        have hz := congrFun (congrFun (congrFun hy (p+1)) q) (show p+1+q=np by omega)
        erw [tot_d_coord N n np p (p+1) q hnp rfl hp] at hz
        change _ = (N.comp (p+1) q).zero at hz
        have hz' := congrArg (signAct (N.comp (p+1) q) q) hz
        rw [sign_self (hn.isAb _ _), sign_zero (hn.isAb _ _)] at hz'
        exact hsur p (p-1) (p+1) q (by omega) rfl _ hz'
      let x : (totComp M n).car := fun p q hp => Classical.choose (aux p q hp)
      have hw (p q : Int) (hp : p+q=nm) :
          ∃ w : (N.comp p q).car,
            (N.comp (p+1) q).add (y (p+1) q (by omega))
              ((N.comp (p+1) q).neg (f.fn (p+1) q (x (p+1) q (by omega)))) =
            N.d p (p+1) q rfl w := by
        have a := Classical.choose_spec (aux (p+1) q (by omega))
        obtain ⟨w, _, hw⟩ := a
        have h : p+1-1=p := by omega
        have aux' (b : Int) (hb : b=p) (hh : b+1=p+1) (v : (N.comp b q).car)
            (hv : (N.comp (p+1) q).add (y (p+1) q (by omega))
              ((N.comp (p+1) q).neg (f.fn (p+1) q (x (p+1) q (by omega)))) = N.d b (p+1) q hh v) :
            ∃ w : (N.comp p q).car,
              (N.comp (p+1) q).add (y (p+1) q (by omega))
                ((N.comp (p+1) q).neg (f.fn (p+1) q (x (p+1) q (by omega)))) = N.d p (p+1) q rfl w := by
          subst b
          exact ⟨v, hv⟩
        exact aux' _ h _ w hw
      let w : (totComp N nm).car := fun p q hp => signAct (N.comp p q) q (Classical.choose (hw p q hp))
      refine ⟨x, w, ?_, ?_⟩
      · funext p q hp
        erw [tot_d_coord M n np (p-1) p q hnp (by omega) (by omega) hp]
        have aux' (a : Int) (ha : a+1=p) (hh : a+q=n) :
            signAct (M.comp p q) q (M.d a p q ha (x a q hh)) = (M.comp p q).zero := by
          subst p
          obtain ⟨_, h, _⟩ := Classical.choose_spec (aux a q hh)
          change M.d a (a+1) q rfl (x a q hh) = _ at h
          rw [h, sign_zero (hm.isAb _ _)]
        exact aux' _ (by omega) (by omega)
      · funext p q hp
        change (N.comp p q).add (y p q hp) ((N.comp p q).neg (f.fn p q (x p q hp))) = _
        erw [tot_d_coord N nm n (p-1) p q hnm (by omega) (by omega) hp]
        have aux' (a : Int) (ha : a+1=p) (hh : a+q=nm) :
            (N.comp p q).add (y p q hp) ((N.comp p q).neg (f.fn p q (x p q hp))) =
              signAct (N.comp p q) q (N.d a p q ha (w a q hh)) := by
          subst p
          dsimp only [w]
          rw [fsign (hn.isAb _ _) (hn.isAb _ _) _ (hn.d_add _ _ _ _), sign_self (hn.isAb _ _)]
          exact Classical.choose_spec (hw a q hh)
        exact aux' _ (by omega) (by omega)
  · rintro ⟨hf, hinj, hsur⟩
    have hfb := reflectHom f hm hn hf
    have hfa := hfb.map_add
    refine ⟨hfb, ?_, ?_⟩
    · intro p pm pp q hpm hpp x hx
      rintro ⟨v, hv⟩
      have h1 : (totMod M).d (p+q) (pp+q) (by omega) (emb M p q _ rfl x) =
          (totComp M (pp+q)).zero := by
        rw [emb_d hm p pp q _ _ hpp (by omega) rfl rfl, hx, sign_zero (hm.isAb _ _), emb_zero]
      have h2 : (totMap f).fn (p+q) (emb M p q _ rfl x) =
          (totMod N).d (pm+q) (p+q) (by omega) (emb N pm q _ rfl (signAct (N.comp pm q) q v)) := by
        rw [emb_map hm hn hfa, emb_d hn pm p q _ _ hpm (by omega) rfl rfl,
          fsign (hn.isAb _ _) (hn.isAb _ _) _ (hn.d_add _ _ _ _), sign_self (hn.isAb _ _), hv]
      obtain ⟨u, hu⟩ := hinj (p+q) (pm+q) (pp+q) (by omega) (by omega) _ h1 ⟨_, h2⟩
      have h := congrFun (congrFun (congrFun hu p) q) rfl
      erw [emb_eq, tot_d_coord M (pm+q) (p+q) pm p q (by omega) hpm rfl rfl] at h
      refine ⟨signAct (M.comp pm q) q (u pm q rfl), ?_⟩
      rw [fsign (hm.isAb _ _) (hm.isAb _ _) _ (hm.d_add _ _ _ _)]
      exact h
    · intro p pm pp q hpm hpp y hy
      have h1 : (totMod N).d (p+q) (pp+q) (by omega) (emb N p q _ rfl y) =
          (totComp N (pp+q)).zero := by
        rw [emb_d hn p pp q _ _ hpp (by omega) rfl rfl, hy, sign_zero (hn.isAb _ _), emb_zero]
      obtain ⟨x, w, hx, hw⟩ := hsur (p+q) (pm+q) (pp+q) (by omega) (by omega) _ h1
      refine ⟨x p q rfl, signAct (N.comp pm q) q (w pm q rfl), ?_, ?_⟩
      · have h := congrFun (congrFun (congrFun hx pp) q) rfl
        erw [tot_d_coord M (p+q) (pp+q) p pp q (by omega) hpp rfl rfl] at h
        change _ = (M.comp pp q).zero at h
        have h' := congrArg (signAct (M.comp pp q) q) h
        simpa only [sign_self (hm.isAb _ _), sign_zero (hm.isAb _ _)] using h'
      · have h := congrFun (congrFun (congrFun hw p) q) rfl
        change (N.comp p q).add (emb N p q _ rfl y p q rfl) ((N.comp p q).neg (f.fn p q (x p q rfl))) = _ at h
        erw [emb_eq, tot_d_coord N (pm+q) (p+q) pm p q (by omega) hpm rfl rfl] at h
        rw [fsign (hn.isAb _ _) (hn.isAb _ _) _ (hn.d_add _ _ _ _)]
        exact h

end OMA.Aux_mo_416300

namespace OMA.Aux_mo_416300
open OMA.S_mo_416300

theorem totHtpy {R : RawGrRing} {M N : RawBiGrComplex R} {f g : BiGrHom M N}
    (hm : IsBiGrComplex M) (hn : IsBiGrComplex N) :
    IsBiGrHomotopic f g → IsDgHomotopic (totMap f) (totMap g) := by
  rintro ⟨h, ha, hr, hd⟩
  let H (n m : Int) (hh : m+1=n) (x : (totComp M n).car) : (totComp N m).car :=
    fun p q hp => signAct (N.comp p q) q (h (p+1) p q rfl (x (p+1) q (by omega)))
  have Hcoord (n m p p' q : Int) (hh : m+1=n) (hp : p'+1=p)
      (hn : p+q=n) (hm : p'+q=m) (x : (totComp M n).car) :
      H n m hh x p' q hm = signAct (N.comp p' q) q (h p p' q hp (x p q hn)) := by
    subst p
    rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · intro n m hh x y
    funext p q hp
    dsimp only [H, totMod, totComp]
    rw [ha, sign_add (hn.isAb _ _)]
  · intro i n m n' m' hnm hnm' hna hma r x
    funext p q hp
    change H n' m' hnm' ((totMod M).act i n n' hna r x) p q hp =
      signAct (totComp N m') i ((totMod N).act i m m' hma r (H n m hnm x)) p q hp
    erw [Hcoord n' m' (p+1) p q hnm' rfl (by omega) hp,
      tot_act_coord M i n n' (p+1) (q-i) q hna (by omega) (by omega) (by omega),
      totSign, tot_act_coord N i m m' p (q-i) q hma (by omega) (by omega) hp,
      Hcoord n m (p+1) p (q-i) hnm rfl (by omega) (by omega), hr,
      fsign (hn.isAb _ _) (hn.isAb _ _) _ (hn.act_add_right _ _ _ _ _ _), sign_sign (hn.isAb _ _)]
    have he : i + (q-i) = q := by omega
    congr 1
    exact he.symm
  · intro n nm np hnm hnp x
    funext p q hp
    change (N.comp p q).add (f.fn p q (x p q hp)) ((N.comp p q).neg (g.fn p q (x p q hp))) =
      (N.comp p q).add ((totMod N).d nm n hnm (H n nm hnm x) p q hp)
        (H np n hnp ((totMod M).d n np hnp x) p q hp)
    erw [tot_d_coord N nm n (p-1) p q hnm (by omega) (by omega) hp,
      Hcoord n nm p (p-1) q hnm (by omega) hp (by omega),
      Hcoord np n (p+1) p q hnp rfl (by omega) hp,
      tot_d_coord M n np p (p+1) q hnp rfl hp (by omega),
      fsign (hn.isAb _ _) (hn.isAb _ _) _ (hn.d_add _ _ _ _), sign_self (hn.isAb _ _),
      fsign (hm.isAb _ _) (hn.isAb _ _) _ (ha _ _ _ _), sign_self (hn.isAb _ _)]
    exact hd p (p-1) (p+1) q (by omega) rfl _

theorem sign_shift {A : RawAbGrp} (ha : IsAbGrp A) (q : Int) (x : A.car) :
    signAct A q (A.neg x) = signAct A (q-1) x := by
  by_cases h : q%2=0
  · simp [signAct, h, show (q-1)%2≠0 by omega]
  · simp [signAct, h, show (q-1)%2=0 by omega, negneg ha]

theorem dgIso_of_inverse {R : RawGrRing} {A B : RawDgMod R} (f : DgHom A B)
    (hf : IsDgHom f) (g : DgHom B A)
    (hl : ∀ n x, g.fn n (f.fn n x) = x) (hr : ∀ n y, f.fn n (g.fn n y) = y) : IsDgIso f := by
  have hi (n : Int) : Function.Injective (f.fn n) := fun x y h => by
    have z := congrArg (g.fn n) h
    simpa only [hl] using z
  refine ⟨hf, g, ⟨?_, ?_, ?_⟩, hl, hr⟩
  · intro n x y; apply hi n; rw [hr, hf.map_add, hr, hr]
  · intro i n m h r x; apply hi m; rw [hr, hf.map_act, hr]
  · intro n m h x; apply hi m; rw [hr, hf.map_d, hr]

theorem coord_cast {F : Int → Int → Type} {n p q a b : Int}
    (x : ∀ p q : Int, p+q=n → F p q) (hp : p+q=n) (ha : a+b=n)
    (hpa : a=p) (hqb : b=q) (hT : F a b=F p q) :
    cast hT (x a b ha) = x p q hp := by
  subst a
  subst b
  rfl

theorem shearValid {R : RawGrRing} {M : RawBiGrComplex R} (hm : IsBiGrComplex M) :
    IsDgIso (shearIso M) := by
  let g : DgHom (totMod (shearComplex M)) (totMod M) :=
    ⟨fun n x p q hp =>
      cast (show (M.comp (p-1+1) (q+1-1)).car = (M.comp p q).car by
        rw [sub_add_cancel, add_sub_cancel_right])
        (x (p-1) (q+1) (by omega))⟩
  have hshear : IsDgHom (shearIso M) := by
    constructor
    · intro n x y; funext p q hp; rfl
    · intro i n m h r x
      funext p q hp
      erw [tot_act_coord (shearComplex M) i n m p (q-i) q h (by omega) (by omega) hp]
      change (totMod M).act i n m h r x (p+1) (q-1) (by omega) =
        M.act i (p+1) (q-i-1) (q-1) (by omega) r (x (p+1) (q-i-1) (by omega))
      exact tot_act_coord M i n m (p+1) (q-i-1) (q-1) h (by omega) (by omega) (by omega) r x
    · intro n m h x
      funext p q hp
      erw [tot_d_coord (shearComplex M) n m (p-1) p q h (by omega) (by omega) hp]
      change (totMod M).d n m h x (p+1) (q-1) (by omega) =
        signAct (M.comp (p+1) (q-1)) q
          ((M.comp (p+1) (q-1)).neg (M.d (p-1+1) (p+1) (q-1) (by omega) (x (p-1+1) (q-1) (by omega))))
      erw [tot_d_coord M n m (p-1+1) (p+1) (q-1) h (by omega) (by omega) (by omega),
        sign_shift (hm.isAb _ _)]
  apply dgIso_of_inverse _ hshear g
  · intro n x; funext p q hp
    change cast _ (x (p-1+1) (q+1-1) _) = x p q hp
    apply coord_cast (F := fun p q => (M.comp p q).car) x hp _ <;> omega
  · intro n x; funext p q hp
    change cast _ (x (p+1-1) (q-1+1) _) = x p q hp
    apply coord_cast (F := fun p q => ((shearComplex M).comp p q).car) x hp _ <;> omega

end OMA.Aux_mo_416300

namespace OMA.Aux_mo_416300
open OMA.S_mo_416300

theorem partTwo : part2_fixed_internal_full_faithfulness := by
  intro R M N hR hm hn hm0 hn0
  constructor
  · intro f g h
    cases f with
    | mk f =>
      cases g with
      | mk g =>
        congr
        funext p q x
        have a := congrArg (fun (k : DgHom (totMod M) (totMod N)) =>
          k.fn (p+q) (emb M p q _ rfl x) p q rfl) h
        change f p q (emb M p q _ rfl x p q rfl) = g p q (emb M p q _ rfl x p q rfl) at a
        rw [emb_eq] at a
        exact a
  · intro g hg
    let f : BiGrHom M N := ⟨fun p q x => g.fn (p+q) (emb M p q _ rfl x) p q rfl⟩
    have he : totMap f = g := by
      cases g with
      | mk g =>
        change DgHom.mk _ = DgHom.mk g
        congr
        funext n x p q hp
        by_cases hq : q=0
        · subst q
          subst n
          have hx : emb M p 0 (p+0) rfl (x p 0 rfl) = x := by
            funext a b hab
            by_cases hb : b=0
            · subst b
              have : a=p := by omega
              subst a
              exact emb_eq rfl _
            · rw [emb_ne rfl _ _ hb]
              exact (hm0 a b hb _).symm
          change g (p+0) (emb M p 0 _ rfl (x p 0 rfl)) p 0 rfl = _
          erw [hx]
        · exact (hn0 p q hq _).trans (hn0 p q hq _).symm
    refine ⟨f, reflectHom f hm hn ?_, he⟩
    rw [he]
    exact hg

end OMA.Aux_mo_416300

namespace OMA.Aux_mo_416300
open OMA.S_mo_416300

theorem zeroAbValid : IsAbGrp zeroAbGrp := by
  constructor <;> intros <;> rfl

theorem intAbValid : IsAbGrp intAbGrp := by
  exact ⟨Int.add_assoc, Int.zero_add, (fun x => show x + -x = 0 from add_neg_cancel x), Int.add_comm⟩

def polyVal (i : Int) : (polyDeg i).car → Int :=
  match i with
  | .ofNat _ => id
  | .negSucc _ => fun _ => 0

theorem polyVal_inj (i : Int) : Function.Injective (polyVal i) := by
  cases i
  · exact fun _ _ h => h
  · intro a b _; cases a; cases b; rfl

theorem polyVal_zero (i : Int) : polyVal i (polyDeg i).zero = 0 := by
  cases i <;> rfl

theorem polyVal_add (i : Int) (a b : (polyDeg i).car) :
    polyVal i ((polyDeg i).add a b) = polyVal i a + polyVal i b := by
  cases i <;> rfl

theorem polyVal_mul (i j k : Int) (h : i+j=k) (a : (polyDeg i).car) (b : (polyDeg j).car) :
    polyVal k (polyGrRing.mul i j k h a b) = polyVal i a * polyVal j b := by
  cases i <;> cases j <;> cases k
  · rfl
  · exfalso
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h
    omega
  · change (0 : Int) = _ * 0
    exact (mul_zero _).symm
  · change (0 : Int) = _ * 0
    exact (mul_zero _).symm
  · change (0 : Int) = 0 * _
    exact (zero_mul _).symm
  · change (0 : Int) = 0 * _
    exact (zero_mul _).symm
  · rfl
  · rfl

theorem polyValid : IsGrRing polyGrRing := by
  constructor
  · intro i; cases i
    · exact intAbValid
    · exact zeroAbValid
  · intro i j k h a b c
    apply polyVal_inj k
    change polyVal k (polyGrRing.mul i j k h ((polyDeg i).add a b) c) =
      polyVal k ((polyDeg k).add (polyGrRing.mul i j k h a c) (polyGrRing.mul i j k h b c))
    erw [polyVal_mul, polyVal_add, polyVal_add, polyVal_mul, polyVal_mul, add_mul]
  · intro i j k h a b c
    apply polyVal_inj k
    change polyVal k (polyGrRing.mul i j k h a ((polyDeg j).add b c)) =
      polyVal k ((polyDeg k).add (polyGrRing.mul i j k h a b) (polyGrRing.mul i j k h a c))
    erw [polyVal_mul, polyVal_add, polyVal_add, polyVal_mul, polyVal_mul, mul_add]
  · intros
    apply polyVal_inj
    erw [polyVal_mul, polyVal_mul, polyVal_mul, polyVal_mul, mul_assoc]
  · intro i h a
    apply polyVal_inj i
    erw [polyVal_mul]
    change 1 * polyVal i a = polyVal i a
    exact one_mul _
  · intro i h a
    apply polyVal_inj i
    erw [polyVal_mul]
    change polyVal i a * 1 = polyVal i a
    exact mul_one _
  · intros; rfl

theorem augComp_off (p q : Int) (h : p ≠ 0 ∨ q ≠ 0) :
    augComp p q = zeroAbGrp := by
  rcases p with (p|p) <;> rcases q with (q|q)
  · cases p <;> cases q <;> first | rfl | (change (0 : Int) ≠ 0 ∨ (0 : Int) ≠ 0 at h; simp at h)
  · cases p <;> rfl
  · rfl
  · rfl

theorem augGrp (p q : Int) : IsAbGrp (augComp p q) := by
  by_cases h : p=0 ∧ q=0
  · obtain ⟨rfl, rfl⟩ := h
    exact intAbValid
  · rw [augComp_off p q (by omega)]
    exact zeroAbValid

def augVal (p q : Int) (x : (augComp p q).car) : Int :=
  if h : p=0 ∧ q=0 then cast (by obtain ⟨rfl,rfl⟩ := h; rfl) x else 0

theorem augVal_inj (p q : Int) : Function.Injective (augVal p q) := by
  by_cases h : p=0 ∧ q=0
  · obtain ⟨rfl,rfl⟩ := h
    intro a b h
    exact h
  · intro a b _
    have hh := augComp_off p q (by omega)
    have hs : Subsingleton (augComp p q).car := by
      rw [hh]
      change Subsingleton PUnit
      infer_instance
    exact hs.elim a b

theorem augVal_zero (p q : Int) : augVal p q (augComp p q).zero = 0 := by
  by_cases h : p=0 ∧ q=0
  · obtain ⟨rfl,rfl⟩ := h; rfl
  · simp [augVal, h]

theorem augVal_add (p q : Int) (a b : (augComp p q).car) :
    augVal p q ((augComp p q).add a b) = augVal p q a + augVal p q b := by
  by_cases h : p=0 ∧ q=0
  · obtain ⟨rfl,rfl⟩ := h; rfl
  · simp [augVal, h]

theorem augVal_neg (p q : Int) (a : (augComp p q).car) :
    augVal p q ((augComp p q).neg a) = -augVal p q a := by
  by_cases h : p=0 ∧ q=0
  · obtain ⟨rfl,rfl⟩ := h; rfl
  · simp [augVal, h]

theorem augVal_off (p q : Int) (h : p ≠ 0 ∨ q ≠ 0) (x : (augComp p q).car) :
    augVal p q x = 0 := by
  simp [augVal, show ¬(p=0 ∧ q=0) by omega]

def scalar (i : Int) (a : (polyDeg i).car) : Int :=
  if i=0 then polyVal i a else 0

theorem scalar_add (i : Int) (a b : (polyDeg i).car) :
    scalar i ((polyDeg i).add a b) = scalar i a + scalar i b := by
  by_cases h : i=0 <;> simp [scalar, h, polyVal_add]

theorem scalar_mul (i j k : Int) (h : i+j=k) (a : (polyDeg i).car) (b : (polyDeg j).car) :
    scalar k (polyGrRing.mul i j k h a b) = scalar i a * scalar j b := by
  by_cases hk : k=0
  · by_cases hi : i=0
    · have hj : j=0 := by omega
      simp [scalar, hk, hi, hj, polyVal_mul]
    · have hj : j≠0 := by omega
      have hn : i < 0 ∨ j < 0 := by omega
      have hz (l : Int) (hl : l < 0) (x : (polyDeg l).car) : polyVal l x = 0 := by
        cases l
        · simp only [Int.ofNat_eq_natCast] at hl
          omega
        · rfl
      rcases hn with hn | hn
      · erw [show scalar k (polyGrRing.mul i j k h a b) = polyVal k (polyGrRing.mul i j k h a b) by simp [scalar, hk],
          polyVal_mul, hz i hn]
        simp [scalar, hi, hj]
      · erw [show scalar k (polyGrRing.mul i j k h a b) = polyVal k (polyGrRing.mul i j k h a b) by simp [scalar, hk],
          polyVal_mul, hz j hn]
        simp [scalar, hi, hj]
  · by_cases hi : i=0
    · have hj : j≠0 := by omega
      simp [scalar, hk, hi, hj]
    · simp [scalar, hk, hi]

theorem augVal_act (i p q q' : Int) (h : i+q=q') (r : (polyDeg i).car) (x : (augComp p q).car) :
    augVal p q' (augMod.act i p q q' h r x) = scalar i r * augVal p q x := by
  by_cases hp : p=0
  · subst p
    by_cases hi : i=0
    · subst i
      by_cases hq : q=0
      · subst q
        have he : q'=0 := by omega
        subst he
        rfl
      · have hne : q'≠0 := by omega
        erw [augVal_off _ _ (Or.inr hne), augVal_off _ _ (Or.inr hq), mul_zero]
    · by_cases hq' : q'=0
      · subst hq'
        have hq : q≠0 := by omega
        have hz : augMod.act i 0 q 0 h r x = (augComp 0 0).zero := by
          cases i with
          | ofNat i =>
            cases i
            · exact (hi rfl).elim
            · rfl
          | negSucc i => rfl
        erw [hz, augVal_zero]
        simp [scalar, hi]
      · erw [augVal_off _ _ (Or.inr hq')]
        simp [scalar, hi]
  · erw [augVal_off _ _ (Or.inl hp), augVal_off _ _ (Or.inl hp), mul_zero]

theorem augValid : IsBiGrComplex augMod := by
  constructor
  · exact augGrp
  · intro i p q q' h a b x
    apply augVal_inj p q'
    change augVal p q' (augMod.act i p q q' h ((polyDeg i).add a b) x) = _
    erw [augVal_act, scalar_add, augVal_add, augVal_act, augVal_act, add_mul]
  · intro i p q q' h a x y
    apply augVal_inj p q'
    erw [augVal_act, augVal_add, augVal_add, augVal_act, augVal_act, mul_add]
  · intros
    apply augVal_inj
    erw [augVal_act, scalar_mul, augVal_act, augVal_act, mul_assoc]
  · intro p q h x
    apply augVal_inj p q
    erw [augVal_act]
    change 1 * augVal p q x = augVal p q x
    exact one_mul _
  · intro p p' q h x y
    exact ((augGrp p' q).zero_add _).symm
  · intro i p p' q q' hp hq r x
    symm
    exact fzero (augGrp p' q)
      (augGrp p' q')
      _ (by intro a b; apply augVal_inj p' q'; erw [augVal_act, augVal_add, augVal_add, augVal_act, augVal_act, mul_add])
  · intros; rfl

end OMA.Aux_mo_416300

namespace OMA.Aux_mo_416300
open OMA.S_mo_416300

theorem cohValid {R : RawGrRing} {M : RawBiGrComplex R} (hm : IsBiGrComplex M) :
    IsBiGrComplex (shiftCoh M) := by
  constructor
  · intro p q; exact hm.isAb (p+1) q
  · intros; exact hm.act_add_left ..
  · intros; exact hm.act_add_right ..
  · intros; exact hm.act_mul ..
  · intros; exact hm.act_one ..
  · intro p p' q h x y
    change (M.comp (p'+1) q).neg (M.d (p+1) (p'+1) q _ ((M.comp (p+1) q).add x y)) = _
    erw [hm.d_add]
    let := grp (hm.isAb (p'+1) q)
    exact neg_add _ _
  · intro i p p' q q' hp hq r x
    change (M.comp (p'+1) q').neg (M.d (p+1) (p'+1) q' _ (M.act i (p+1) q q' hq r x)) =
      M.act i (p'+1) q q' hq r ((M.comp (p'+1) q).neg (M.d (p+1) (p'+1) q _ x))
    erw [hm.d_act, fneg (hm.isAb _ _) (hm.isAb _ _) _ (hm.act_add_right _ _ _ _ _ _)]
  · intro p p' p'' q h1 h2 x
    change (M.comp (p''+1) q).neg (M.d (p'+1) (p''+1) q _ ((M.comp (p'+1) q).neg (M.d (p+1) (p'+1) q _ x))) =
      (M.comp (p''+1) q).zero
    erw [fneg (hm.isAb _ _) (hm.isAb _ _) _ (hm.d_add _ _ _ _), negneg (hm.isAb _ _), hm.d_sq]

theorem intPosValid {R : RawGrRing} {M : RawBiGrComplex R} (hm : IsBiGrComplex M) :
    IsBiGrComplex (shiftIntPos M) := by
  constructor
  · intro p q; exact hm.isAb p (q+1)
  · intros; exact hm.act_add_left ..
  · intros; exact hm.act_add_right ..
  · intros; exact hm.act_mul ..
  · intros; exact hm.act_one ..
  · intros; exact hm.d_add ..
  · intros; exact hm.d_act ..
  · intros; exact hm.d_sq ..

abbrev C := shiftCoh augMod
abbrev I := shiftIntPos augMod

theorem cd_zero (p p' q : Int) (h : p+1=p') (x : (C.comp p q).car) :
    C.d p p' q h x = (C.comp p' q).zero := by
  exact negzero (augGrp (p'+1) q)

theorem id_zero (p p' q : Int) (h : p+1=p') (x : (I.comp p q).car) :
    I.d p p' q h x = (I.comp p' q).zero := rfl

theorem tot_d_zero {R : RawGrRing} {M : RawBiGrComplex R} (hm : IsBiGrComplex M)
    (hd : ∀ p p' q (h : p+1=p') x, M.d p p' q h x = (M.comp p' q).zero)
    (n m : Int) (h : n+1=m) (x : (totComp M n).car) :
    (totMod M).d n m h x = (totComp M m).zero := by
  funext p q hp
  erw [tot_d_coord M n m (p-1) p q h (by omega) (by omega) hp, hd, sign_zero (hm.isAb _ _)]
  rfl

def augIso : DgHom (totMod C) (totMod I) where
  fn n x p q h :=
    cast (show (augComp (p-1+1) (q+1)).car = (augComp p (q+1)).car by rw [sub_add_cancel])
      (x (p-1) (q+1) (by omega))

def augInv : DgHom (totMod I) (totMod C) where
  fn n x p q h :=
    cast (show (augComp (p+1) (q-1+1)).car = (augComp (p+1) q).car by rw [sub_add_cancel])
      (x (p+1) (q-1) (by omega))

theorem augVal_cast {p q p' q' : Int} (hp : p=p') (hq : q=q')
    (h : (augComp p q).car = (augComp p' q').car) (x : (augComp p q).car) :
    augVal p' q' (cast h x) = augVal p q x := by
  subst p'; subst q'; rfl

theorem augIso_coord (n p q : Int) (h : p+q=n) (x : (totComp C n).car) :
    augVal p (q+1) (augIso.fn n x p q h) =
      augVal (p-1+1) (q+1) (x (p-1) (q+1) (by omega)) := by
  apply augVal_cast <;> omega

theorem augIsoValid : IsDgIso augIso := by
  have hf : IsDgHom augIso := by
    constructor
    · intro n x y
      funext p q hp
      apply augVal_inj p (q+1)
      change augVal p (q+1) (augIso.fn n ((totComp C n).add x y) p q hp) =
        augVal p (q+1) ((augComp p (q+1)).add (augIso.fn n x p q hp) (augIso.fn n y p q hp))
      erw [augIso_coord, augVal_add, augVal_add, augIso_coord, augIso_coord]
    · intro i n m h r x
      funext p q hp
      apply augVal_inj p (q+1)
      erw [augIso_coord,
        tot_act_coord C i n m (p-1) (q-i+1) (q+1) h (by omega) (by omega) (by omega),
        tot_act_coord I i n m p (q-i) q h (by omega) (by omega) hp]
      change augVal (p-1+1) (q+1) (augMod.act i (p-1+1) (q-i+1) (q+1) _ r (x (p-1) (q-i+1) _)) =
        augVal p (q+1) (augMod.act i p (q-i+1) (q+1) _ r (augIso.fn n x p (q-i) _))
      erw [augVal_act, augVal_act, augIso_coord]
    · intro n m h x
      erw [tot_d_zero (cohValid augValid) cd_zero n m h x,
        tot_d_zero (intPosValid augValid) id_zero n m h (augIso.fn n x)]
      funext p q hp
      apply augVal_inj p (q+1)
      erw [augIso_coord]
      exact (augVal_zero _ _).trans (augVal_zero _ _).symm
  apply dgIso_of_inverse augIso hf augInv
  · intro n x; funext p q hp
    change cast _ (cast _ (x (p+1-1) (q-1+1) _)) = x p q hp
    erw [cast_cast]
    apply coord_cast (F := fun p q => (C.comp p q).car) x hp _ <;> omega
  · intro n x; funext p q hp
    change cast _ (cast _ (x (p-1+1) (q+1-1) _)) = x p q hp
    erw [cast_cast]
    apply coord_cast (F := fun p q => (I.comp p q).car) x hp _ <;> omega

theorem noRoof : ¬ ∃ (X : RawBiGrComplex polyGrRing)
      (s : BiGrHom X C) (t : BiGrHom X I),
      IsBiGrComplex X ∧ IsBiGrQuasiIso s ∧ IsBiGrQuasiIso t := by
  rintro ⟨X,s,t,hX,hs,ht⟩
  obtain ⟨x,w,hx,hw⟩ := hs.2.2 (-1) (-2) 0 0 (by decide) (by decide) (1 : Int)
    (cd_zero (-1) 0 0 (by decide) _)
  have hz : t.fn (-1) 0 x = I.d (-2) (-1) 0 (by decide) ((I.comp (-2) 0).zero) := by
    change (_ : PUnit) = _
    exact Subsingleton.elim _ _
  obtain ⟨u,hu⟩ := ht.2.1 (-1) (-2) 0 0 (by decide) (by decide) x hx ⟨_,hz⟩
  have hsz : s.fn (-1) 0 x = (C.comp (-1) 0).zero := by
    erw [hu, hs.1.map_d, cd_zero]
  erw [hsz, cd_zero] at hw
  change (1 : Int) + -0 = 0 at hw
  omega

theorem partOne : part1_comparison_functor := by
  intro R hR
  refine ⟨fun _ hm => totValid hm, fun _ _ _ hm hn hf => totHom hm hn hf,
    ?_, ?_, fun _ _ _ _ hm hn h => totHtpy hm hn h,
    fun _ _ f hm hn => totQI f hm hn, fun _ hm => shearValid hm⟩
  · intro M; rfl
  · intro M N P g f; rfl

theorem partThree : part3_non_inclusion_witness :=
  ⟨polyValid, augValid, cohValid augValid, intPosValid augValid, ⟨augIso, augIsoValid⟩, noRoof⟩

end OMA.Aux_mo_416300

theorem OMA.solution : type_of% @OMA.S_mo_416300.main := by
  exact ⟨OMA.Aux_mo_416300.partOne, OMA.Aux_mo_416300.partTwo, OMA.Aux_mo_416300.partThree⟩
