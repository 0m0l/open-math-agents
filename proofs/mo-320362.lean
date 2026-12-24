import OMAStatements.S_mo_320362

open OMA.S_mo_320362
namespace Aux320
noncomputable section
universe u
variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable (m : B →L[ℂ] B →L[ℂ] B) (l r : StrongDual ℂ B) {n : ℕ}

abbrev Fn (B : Type u) (n : ℕ) := (Fin n → B) → ℂ
abbrev cons {X : Type u} (a : X) (x : Fin n → X) : Fin (n+1) → X := Fin.cons a x
def cut (f : Fn B (n+1)) (a : B) : Fn B n := fun x => f (cons a x)
def act (a : B) (f : Fn B (n+1)) : Fn B (n+1) :=
  fun x => f (cons (m a (x 0)) (Fin.tail x))
def d (f : Fn B n) : Fn B (n+1) := fun x =>
  (∑ i : Fin n, (-1 : ℂ) ^ (i.val + 1) * f (mergeVec m i x)) +
    (-1 : ℂ) ^ (n + 1) * f (Fin.init x) * r (x (Fin.last n))
def D (f : Fn B n) : Fn B (n+1) := fun x => l (x 0) * f (Fin.tail x) + d m r f x

lemma valD (f : Cochain B n) :
    ⇑(hochschildDiff m l r n f).toCMM = D m l r f.toCMM := by
  funext x
  unfold D d
  rw [← add_assoc]
  rfl

lemma step (f : Fn B (n+1)) (a : B) :
    cut (d m r f) a = -act m a f - d m r (cut f a) := by
  funext x
  have h0 : mergeVec m (0 : Fin (n+1)) (cons a x) = cons (m a (x 0)) (Fin.tail x) := by
    funext j
    cases j using Fin.cases <;> simp [mergeVec, cons, Fin.tail]
  have hs (i : Fin n) : mergeVec m i.succ (cons a x) = cons a (mergeVec m i x) := by
    funext j
    cases j using Fin.cases <;> simp [mergeVec, cons]
  have hi : Fin.init (cons a x) = cons a (Fin.init x) := by
    funext j
    cases j using Fin.cases <;> simp [Fin.init, cons]
  simp only [cut, d, Fin.sum_univ_succ, h0, hs, hi, Pi.sub_apply, Pi.neg_apply, act,
    Fin.val_zero, Fin.val_succ, show Fin.last (n+1) = (Fin.last n).succ from rfl, cons, Fin.cons_succ]
  simp only [pow_succ, pow_zero, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
  ring

lemma dc (f : Fn B n) (a : B) : cut (D m l r f) a = l a • f + cut (d m r f) a := by
  funext x
  simp [cut, D, cons]

lemma dadd (f g : Fn B n) : d m r (f + g) = d m r f + d m r g := by
  funext x
  simp only [d, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  ring

lemma dsm (c : ℂ) (f : Fn B n) : d m r (c • f) = c • d m r f := by
  funext x
  simp only [d, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_left_comm c,
    mul_assoc]

lemma dd (hm : ∀ a b c, m (m a b) c = m a (m b c))
    (hr : ∀ a b, r (m a b) = r a * r b) (f : Fn B n) : d m r (d m r f) = 0 := by
  have hn {k} (g : Fn B k) : d m r (-g) = -d m r g := by
    simpa using dsm m r (-1) g
  induction n with
  | zero =>
    funext x
    have e (y : Fin 1 → B) : Fin.init y = Fin.init (Fin.tail x) := Subsingleton.elim _ _
    simp [d, e, show Fin.init x 0 = x 0 from rfl, mergeVec, hr, Fin.last]
    ring
  | succ n ih =>
    funext x
    obtain ⟨a,y,rfl⟩ : ∃ a y, x = cons a y := ⟨_, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    obtain ⟨b,z,rfl⟩ : ∃ b z, y = cons b z := ⟨_, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    change cut (d m r (d m r f)) a (cons b z) = 0
    rw [step, step, sub_eq_add_neg (-act m a f), dadd, hn, hn, ih]
    have h : cut (act m a f) b = cut f (m a b) := by
      funext t
      simp [cut, act, cons]
    have eq (g : Fn B (n+2)) : act m a g (cons b z) = cut g (m a b) z := by
      simp [act, cut, cons]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.zero_apply, eq]
    change -cut (d m r f) (m a b) z - (-cut (d m r (act m a f)) b z + -0) = 0
    rw [step, step, h]
    simp [act, cons, hm]

lemma square (hm : ∀ a b c, m (m a b) c = m a (m b c))
    (hl : ∀ a b, l (m a b) = l a * l b) (hr : ∀ a b, r (m a b) = r a * r b) (n : ℕ) :
    (hochschildDiff m l r (n+1)).comp (hochschildDiff m l r n) = 0 := by
  apply LinearMap.ext
  intro f
  change (hochschildDiff m l r _ (hochschildDiff m l r _ f)).toCMM =
    (0 : ContinuousMultilinearMap ℂ (fun _ : Fin (n+2) => B) ℂ)
  ext x
  rw [valD, valD]
  obtain ⟨a,y,rfl⟩ : ∃ a y, x = cons a y := ⟨_, Fin.tail x, (Fin.cons_self_tail x).symm⟩
  change cut (D m l r (D m l r f.toCMM)) a y = 0
  have h := congrFun (dd m r hm hr f.toCMM) (cons a y)
  change cut (d m r (d m r f.toCMM)) a y = 0 at h
  rw [step] at h
  rw [dc, step, dc, dadd, dsm]
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, act,
    D, cons, Fin.cons_zero, Fin.tail_cons, hl] at h ⊢
  linear_combination h

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]

def W : ∀ {k}, Fn (Bidual A) k → Prop
  | 0, _ => True
  | _+1, f => (∀ y, ∃ p : StrongDual ℂ A, ∀ F, f (cons F y) = F.toDual p) ∧
      ∀ a, W (cut f (evalBidual A a))

lemma normal (f : Cochain (Bidual A) n) :
    f ∈ normalCochains A n ↔ W f.toCMM := by
  change IsWeakStarCont f ↔ _
  induction n with
  | zero => exact iff_of_true trivial trivial
  | succ n ih =>
    rw [IsWeakStarCont, W]
    apply and_congr_right
    intro _
    exact forall_congr' fun a => ih (f.toCMM.curryLeft (evalBidual A a))

lemma wadd {f g : Fn (Bidual A) n} (hf : W f) (hg : W g) : W (f+g) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun y => ?_, fun a => ih (hf.2 a) (hg.2 a)⟩
    obtain ⟨p,hp⟩ := hf.1 y
    obtain ⟨q,hq⟩ := hg.1 y
    exact ⟨p+q, fun F => by simp [hp, hq]⟩

lemma wsm (c : ℂ) {f : Fn (Bidual A) n} (hf : W f) : W (c • f) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun y => ?_, fun a => ih (hf.2 a)⟩
    obtain ⟨p,hp⟩ := hf.1 y
    exact ⟨c • p, fun F => by simp [hp]⟩

lemma wa (a : A) {f : Fn (Bidual A) (n+1)} (hf : W f) :
    W (act (arensMulCLM A) (evalBidual A a) f) := by
  constructor
  · intro y
    obtain ⟨p,hp⟩ := hf.1 y
    refine ⟨leftDualAct p a, fun F => ?_⟩
    simp only [act, cons, Fin.cons_zero, Fin.tail_cons]
    exact hp (arensMulCLM A (evalBidual A a) F)
  · intro b
    have e : cut (act (arensMulCLM A) (evalBidual A a) f) (evalBidual A b) =
        cut f (evalBidual A (a*b)) := by
      funext y
      simp only [cut, act, cons, Fin.cons_zero, Fin.tail_cons]
      rfl
    rw [e]
    exact hf.2 _

lemma wd (R : ContinuousChar A) {f : Fn (Bidual A) n} (hf : W f) :
    W (d (arensMulCLM A) (extChar R) f) := by
  induction n with
  | zero =>
    refine ⟨fun y => ⟨(-f y) • R.toCLM, fun F => ?_⟩, fun _ => trivial⟩
    have e : Fin.init (cons F y) = y := Subsingleton.elim _ _
    simp only [d, e, Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_one,
      neg_one_mul, map_smul, smul_eq_mul]
    rfl
  | succ n ih =>
    constructor
    · intro y
      obtain ⟨p,hp⟩ := hf.1 (Fin.tail y)
      have ex : ∃ q : StrongDual ℂ A, ∀ F, d (arensMulCLM A) (extChar R) (cut f F) y =
          F.toDual q := by
        choose t ht using hf.1
        refine ⟨(∑ i : Fin n, (-1 : ℂ) ^ (i.val+1) • t (mergeVec (arensMulCLM A) i y)) +
          ((-1 : ℂ) ^ (n+1) * extChar R (y (Fin.last n))) • t (Fin.init y), fun F => ?_⟩
        simp only [d, cut, ht, map_add, map_sum, map_smul, smul_eq_mul]
        ring
      obtain ⟨q,hq⟩ := ex
      refine ⟨-bidualAct (y 0) p - q, fun F => ?_⟩
      change cut (d _ _ f) F y = _
      rw [step, Pi.sub_apply, Pi.neg_apply, hq, map_sub, map_neg]
      unfold act
      rw [hp]
      rfl
    · intro a
      rw [step]
      simpa [sub_eq_add_neg] using wadd (wsm (-1) (wa a hf)) (wsm (-1) (ih (hf.2 a)))

lemma preserves (L R : ContinuousChar A) {f : Cochain (Bidual A) n}
    (hf : f ∈ normalCochains A n) :
    hochschildDiff (arensMulCLM A) (extChar L) (extChar R) n f ∈ normalCochains A (n+1) := by
  rw [normal, valD]
  rw [normal] at hf
  let g : Fn (Bidual A) (n+1) := fun x => extChar L (x 0) * f.toCMM (Fin.tail x)
  have hg : W g := by
    constructor
    · intro y
      refine ⟨f.toCMM y • L.toCLM, fun F => ?_⟩
      simp only [g, cons, Fin.cons_zero, Fin.tail_cons, map_smul, smul_eq_mul]
      rw [mul_comm]
      rfl
    · intro a
      have e : cut g (evalBidual A a) = L.toCLM a • ⇑f.toCMM := by
        funext y
        simp only [cut, g, cons, Fin.cons_zero, Fin.tail_cons]
        rfl
      rw [e]
      exact wsm _ hf
  exact wadd hg (wd R hf)

lemma bound {f : Fn (Bidual A) n} (hf : W f) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ x : Fin n → A, ‖f (evalBidual A ∘ x)‖ ≤ C * ∏ i, ‖x i‖)
    (y : Fin n → Bidual A) : ‖f y‖ ≤ C * ∏ i, ‖y i‖ := by
  induction n generalizing C with
  | zero =>
    have e : y = evalBidual A ∘ (0 : Fin 0 → A) := Subsingleton.elim _ _
    simpa [e] using h 0
  | succ n ih =>
    obtain ⟨F,z,rfl⟩ : ∃ F z, y = cons F z := ⟨_, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    obtain ⟨p,hp⟩ := hf.1 z
    have H : ‖p‖ ≤ C * ∏ i, ‖z i‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      intro a
      change ‖(evalBidual A a).toDual p‖ ≤ _
      rw [← hp, mul_right_comm]
      apply ih (hf.2 a) _ (mul_nonneg hc (norm_nonneg _))
      intro x
      have e : evalBidual A ∘ cons a x = cons (evalBidual A a) (evalBidual A ∘ x) := by
        funext i
        cases i using Fin.cases <;> simp [cons]
      simpa only [e, Fin.prod_univ_succ, cons, Fin.cons_zero, Fin.cons_succ, mul_assoc, cut]
        using h (cons a x)
    rw [hp, Fin.prod_univ_succ]
    simp only [cons, Fin.cons_zero, Fin.cons_succ]
    apply (F.toDual.le_opNorm p).trans
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left H (norm_nonneg _)

lemma nb {f : Cochain (Bidual A) n} (hf : f ∈ normalCochains A n) :
    ‖f‖ ≤ ‖restrictCochain A n f‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (f := f.toCMM) (norm_nonneg _)
  exact bound ((normal f).mp hf) _ (norm_nonneg _)
    (fun x => (restrictCochain A n f).toCMM.le_opNorm x)

lemma uniqueN {f g : Cochain (Bidual A) n} (hf : f ∈ normalCochains A n)
    (hg : g ∈ normalCochains A n) (h : restrictCochain A n f = restrictCochain A n g) :
    f = g := by
  have H := nb ((normalCochains A n).sub_mem hf hg)
  rw [map_sub, h, sub_self, norm_zero] at H
  exact sub_eq_zero.mp (norm_le_zero_iff.mp H)

abbrev CM (B : Type u) [NormedAddCommGroup B] [NormedSpace ℂ B] (n : ℕ) :=
  ContinuousMultilinearMap ℂ (fun _ : Fin n => B) ℂ

def pairing (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] :
    StrongDual ℂ A →L[ℂ] StrongDual ℂ (Bidual A) :=
  (LinearMap.mkContinuous
    ({ toFun := fun F : Bidual A => F.toDual
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Bidual A →ₗ[ℂ] StrongDual ℂ (StrongDual ℂ A))
    1 (fun F => by rw [one_mul]; exact le_rfl)).flip

lemma onto (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ) :
    ∀ f : Cochain A n, ∃ g ∈ normalCochains A n, restrictCochain A n g = f := by
  induction n with
  | zero =>
    intro f
    refine ⟨f.toCMM.compContinuousLinearMap (fun _ => (0 : Bidual A →L[ℂ] A)), trivial, ?_⟩
    change (_ : CM A 0) = f.toCMM
    ext x
    exact congrArg f.toCMM (Subsingleton.elim _ _)
  | succ n ih =>
    let P := (restrictCochain A n).domRestrict (normalCochains A n)
    have bij : Function.Bijective P := by
      constructor
      · intro x y h
        exact Subtype.ext (uniqueN x.2 y.2 h)
      · intro f
        obtain ⟨g,hg,e⟩ := ih f
        exact ⟨⟨g,hg⟩,e⟩
    let T := (LinearEquiv.ofBijective P bij).symm
    have re (f : Cochain A n) : restrictCochain A n (T f).val = f :=
      (LinearEquiv.ofBijective P bij).apply_symm_apply f
    let U : CM A n →L[ℂ] CM (Bidual A) n :=
      LinearMap.mkContinuous ((normalCochains A n).subtype.comp T.toLinearMap) 1
        (fun f => by
          rw [one_mul]
          exact (nb (T f).property).trans (le_of_eq (congrArg norm (re f))))
    intro f
    let v := U.comp f.toCMM.curryLeft
    let w := (pairing A).compContinuousMultilinearMap v.flipMultilinear
    let g : CM (Bidual A) (n+1) := w.flipLinear.uncurryLeft
    have ge (F : Bidual A) (y : Fin n → Bidual A) :
        g (cons F y) = F.toDual (v.flipMultilinear y) := by
      simp only [g, ContinuousLinearMap.uncurryLeft_apply, cons, Fin.tail_cons, Fin.cons_zero]
      rfl
    have ga (a : A) : g.curryLeft (evalBidual A a) = v a := by
      ext y
      rw [ContinuousMultilinearMap.curryLeft_apply]
      exact ge _ _
    refine ⟨g, ?_, ?_⟩
    · change IsWeakStarCont (g : Cochain (Bidual A) (n+1))
      refine ⟨fun y => ⟨_, fun F => ge F y⟩, fun a => ?_⟩
      change IsWeakStarCont (g.curryLeft _ : Cochain (Bidual A) n)
      rw [ga]
      exact (T (f.toCMM.curryLeft a)).property
    · change (restrictCochain A _ g).toCMM = f.toCMM
      ext x
      obtain ⟨a,y,rfl⟩ : ∃ a y, x = cons a y := ⟨_, Fin.tail x, (Fin.cons_self_tail x).symm⟩
      change g (evalBidual A ∘ cons a y) = _
      have e : evalBidual A ∘ cons a y = cons (evalBidual A a) (evalBidual A ∘ y) := by
        funext i
        cases i using Fin.cases <;> simp [cons]
      rw [e, ge]
      exact congrArg (fun t : Cochain A n => t.toCMM y) (re (f.toCMM.curryLeft a))

lemma assocB (F G H : Bidual A) :
    arensMulCLM A (arensMulCLM A F G) H = arensMulCLM A F (arensMulCLM A G H) := by
  change (arensMul (arensMul F G) H).toDual = (arensMul F (arensMul G H)).toDual
  ext p
  apply congrArg F.toDual
  ext a
  apply congrArg G.toDual
  ext b
  apply congrArg H.toDual
  ext c
  exact congrArg p (mul_assoc a b c)

lemma charB (L : ContinuousChar A) (F G : Bidual A) :
    extChar L (arensMulCLM A F G) = extChar L F * extChar L G := by
  have e (a : A) : leftDualAct L.toCLM a = L.toCLM a • L.toCLM := by
    ext b
    exact L.map_mul' a b
  have h : bidualAct G L.toCLM = G.toDual L.toCLM • L.toCLM := by
    ext a
    change G.toDual (leftDualAct L.toCLM a) = G.toDual L.toCLM * L.toCLM a
    rw [e, map_smul, smul_eq_mul, mul_comm]
  change F.toDual (bidualAct G L.toCLM) = F.toDual L.toCLM * G.toDual L.toCLM
  rw [h, map_smul, smul_eq_mul, mul_comm]

variable (L R : ContinuousChar A)
abbrev da := hochschildDiff (mulCLM A) L.toCLM R.toCLM
abbrev db := hochschildDiff (arensMulCLM A) (extChar L) (extChar R)
abbrev za := HochschildCocycles (mulCLM A) L.toCLM R.toCLM
abbrev zb := HochschildCocycles (arensMulCLM A) (extChar L) (extChar R)
abbrev ba := HochschildCoboundaries (mulCLM A) L.toCLM R.toCLM
abbrev bb := HochschildCoboundaries (arensMulCLM A) (extChar L) (extChar R)
abbrev zn := NormalCocycles A L R
abbrev bn := NormalCoboundaries A L R

lemma chain (f : Cochain (Bidual A) n) :
    restrictCochain A _ (db L R n f) = da L R n (restrictCochain A n f) := by
  change (restrictCochain A _ (db L R n f)).toCMM = (da L R n _).toCMM
  ext x
  change (db L R n f).toCMM (evalBidual A ∘ x) = _
  have e (i : Fin n) : mergeVec (arensMulCLM A) i (evalBidual A ∘ x) =
      evalBidual A ∘ mergeVec (mulCLM A) i x := by
    funext j
    simp only [mergeVec, Function.comp_apply]
    split_ifs <;> rfl
  unfold da db
  rw [valD, valD]
  simp only [D, d, e]
  rfl

lemma sends (f : zb L R n) : restrictCochain A n f.val ∈ za L R n := by
  change da L R n _ = 0
  rw [← chain, show db L R n f.val = 0 from f.property, map_zero]

def resZ (n : ℕ) : zb L R n →ₗ[ℂ] za L R n :=
  ((restrictCochain A n).domRestrict (zb L R n)).codRestrict _ (sends L R)

def incZ (n : ℕ) : zn L R n →ₗ[ℂ] zb L R n :=
  Submodule.inclusion inf_le_left

def isoZ (n : ℕ) : zn L R n ≃ₗ[ℂ] za L R n := by
  refine LinearEquiv.ofBijective ((resZ L R n).comp (incZ L R n)) ⟨?_, ?_⟩
  · intro f g h
    exact Subtype.ext (uniqueN f.property.2 g.property.2 (congrArg Subtype.val h))
  · intro f
    obtain ⟨g,hg,e⟩ := onto A n f.val
    have hz : db L R n g = 0 := by
      apply uniqueN (preserves L R hg) (Submodule.zero_mem _)
      rw [chain, e, map_zero]
      exact f.property
    exact ⟨⟨g,hz,hg⟩, Subtype.ext e⟩

lemma resB (n : ℕ) : bb L R n ≤ (ba L R n).comap (resZ L R n) := by
  intro f hf
  cases n with
  | zero =>
    have h : f = 0 := hf
    rw [h]
    exact Submodule.zero_mem _
  | succ n =>
    change ∃ g, db L R n g = f.val at hf
    obtain ⟨g,e⟩ := hf
    change ∃ u, da L R n u = restrictCochain A _ f.val
    exact ⟨restrictCochain A n g, by rw [← chain, e]⟩

lemma incB (n : ℕ) : bn L R n ≤ (bb L R n).comap (incZ L R n) := by
  intro f hf
  cases n with
  | zero =>
    have h : f = 0 := hf
    rw [h]
    exact Submodule.zero_mem _
  | succ n =>
    change ∃ g ∈ normalCochains A n, db L R n g = f.val at hf
    obtain ⟨g,_,e⟩ := hf
    exact ⟨g,e⟩

lemma backB (n : ℕ) : ba L R n ≤ (bn L R n).comap (isoZ L R n).symm.toLinearMap := by
  intro f hf
  cases n with
  | zero =>
    have h : f = 0 := hf
    rw [h]
    exact Submodule.zero_mem _
  | succ n =>
    change ∃ g, da L R n g = f.val at hf
    obtain ⟨g,e⟩ := hf
    obtain ⟨u,hu,eu⟩ := onto A n g
    let v := (isoZ L R (n+1)).symm f
    change ∃ w ∈ normalCochains A n, db L R n w = v.val
    refine ⟨u,hu,uniqueN (preserves L R hu) v.property.2 ?_⟩
    rw [chain, eu, e]
    exact congrArg Subtype.val ((isoZ L R (n+1)).apply_symm_apply f).symm

def isoQ (n : ℕ) : (za L R n ⧸ ba L R n) ≃ₗ[ℂ] (zn L R n ⧸ bn L R n) :=
  LinearEquiv.ofLinearMap
    ((ba L R n).mapQ (bn L R n) (isoZ L R n).symm.toLinearMap (backB L R n))
    ((bn L R n).mapQ (ba L R n) (isoZ L R n).toLinearMap
      (fun _ h => resB L R n (incB L R n h)))
    (by
      apply LinearMap.ext
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ f =>
        exact congrArg (fun y => (bn L R n).mkQ y) ((isoZ L R n).symm_apply_apply f))
    (by
      apply LinearMap.ext
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ f =>
        exact congrArg (fun y => (ba L R n).mkQ y) ((isoZ L R n).apply_symm_apply f))

end
end Aux320

open Aux320

theorem OMA.solution : type_of% @OMA.S_mo_320362.main := by
  intro A _ _ _ _ _ L R n
  refine ⟨square _ _ _ (fun a b c => mul_assoc a b c) L.map_mul' R.map_mul' n,
    square _ _ _ assocB (charB L) (charB R) n, sends L R, ?_, isoQ L R n, ?_⟩
  · let i := (bn L R n).mapQ (bb L R n) (incZ L R n) (incB L R n)
    let p := (bb L R n).mapQ (ba L R n) (resZ L R n) (resB L R n)
    refine ⟨i.comp (isoQ L R n).toLinearMap, p, fun _ _ => rfl, fun c => ?_⟩
    have h (x : zn L R n ⧸ bn L R n) : p (i x) = (isoQ L R n).symm x := by
      induction x using Submodule.Quotient.induction_on with
      | _ f => rfl
    exact (h (isoQ L R n c)).trans ((isoQ L R n).symm_apply_apply c)
  · intro f _
    rfl
