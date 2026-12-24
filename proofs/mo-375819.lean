import OMAStatements.S_mo_375819
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_375819.Pf

open OMA.S_mo_375819

variable {N : ℕ}

lemma orth_ext (A B : Orthogonal2N N) (h : A.toFun = B.toFun) : A = B := by
  have hinv : A.invFun = B.invFun := by
    funext v
    have h1 := A.left_inv (B.invFun v)
    rw [h, B.right_inv v] at h1
    exact h1
  cases A; cases B
  simp only at h hinv
  subst h; subst hinv; rfl

lemma unit_ext (A B : UnitaryN N) (h : A.toOrth.toFun = B.toOrth.toFun) : A = B := by
  have := orth_ext _ _ h
  cases A; cases B; simp only at this; subst this; rfl

lemma ur_ext (A B : URGroup N) (h : A.toOrth.toFun = B.toOrth.toFun)
    (hp : A.parity = B.parity) : A = B := by
  have := orth_ext _ _ h
  cases A; cases B; simp only at this hp; subst this; subst hp; rfl

lemma stdConj_stdConj (v : Fin N → ℂ) : stdConj (stdConj v) = v := by
  funext k; exact Complex.conj_conj (v k)

lemma orth_zero (A : Orthogonal2N N) : A.toFun 0 = 0 := by
  have h00 := A.map_add 0 0
  rw [add_zero] at h00
  have h01 := congrArg (fun x => x + -(A.toFun 0)) h00
  simpa only [add_neg_cancel, add_assoc, add_zero] using h01.symm

/-- conjugation as an element of O(2N) -/
def conjOrth (N : ℕ) : Orthogonal2N N where
  toFun := stdConj
  invFun := stdConj
  left_inv := fun v => stdConj_stdConj v
  right_inv := fun v => stdConj_stdConj v
  map_add := fun u v => by funext k; exact map_add (starRingEnd ℂ) (u k) (v k)
  map_smul := fun r v => by
    funext k
    simp only [stdConj, map_mul, Complex.conj_ofReal]
  preserves_inner := fun u v => by
    unfold realInner stdConj
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.conj_re, Complex.conj_im, mul_neg, neg_mul, neg_neg]

/-- conjugation in U^R(N) -/
def cU (N : ℕ) : URGroup N where
  toOrth := conjOrth N
  parity := true
  J_compat := fun v => by
    simp only [↓reduceIte]
    funext k
    simp only [conjOrth, stdConj, stdJ, Pi.neg_apply, map_mul, Complex.conj_I, neg_mul]

/-- power of conjugation -/
def cpow (N : ℕ) : Bool → URGroup N
  | false => urOne N
  | true => cU N

/-- unitary into U^R -/
def iota (A : UnitaryN N) : URGroup N where
  toOrth := A.toOrth
  parity := false
  J_compat := fun v => by simpa using A.comm_J v

/-- U^R with parity false into unitary -/
def toU (A : URGroup N) : UnitaryN N :=
  if h : A.parity = false then
    { toOrth := A.toOrth
      comm_J := fun v => by have := A.J_compat v; rw [h] at this; simpa using this }
  else unitaryOne N

/-- conj power on U -/
def conjPow : Bool → UnitaryN N → UnitaryN N
  | false, A => A
  | true, A => unitaryConj A

lemma iota_toU (A : URGroup N) (h : A.parity = false) : iota (toU A) = A := by
  apply ur_ext
  · unfold toU; rw [dif_pos h]; rfl
  · rw [h]; rfl

lemma toU_iota (A : UnitaryN N) : toU (iota A) = A := by
  apply unit_ext; unfold toU; rw [dif_pos (show (iota A).parity = false from rfl)]; rfl

lemma iota_inj {A B : UnitaryN N} (h : iota A = iota B) : A = B := by
  rw [← toU_iota A, h, toU_iota]

lemma urMul_assoc (A B C : URGroup N) : urMul (urMul A B) C = urMul A (urMul B C) := by
  apply ur_ext
  · rfl
  · show xor (xor A.parity B.parity) C.parity = xor A.parity (xor B.parity C.parity)
    cases A.parity <;> cases B.parity <;> cases C.parity <;> rfl

lemma urMul_one (A : URGroup N) : urMul A (urOne N) = A := by
  apply ur_ext
  · rfl
  · show xor A.parity false = A.parity
    cases A.parity <;> rfl

lemma one_urMul (A : URGroup N) : urMul (urOne N) A = A := by
  apply ur_ext
  · rfl
  · show xor false A.parity = A.parity
    cases A.parity <;> rfl

lemma cpow_mul (a b : Bool) : urMul (cpow N a) (cpow N b) = cpow N (xor a b) := by
  cases a <;> cases b
  · exact urMul_one _
  · exact one_urMul _
  · exact urMul_one _
  · apply ur_ext
    · funext v; exact stdConj_stdConj v
    · rfl

lemma cpow_parity (b : Bool) : (cpow N b).parity = b := by cases b <;> rfl

lemma iota_mul (A B : UnitaryN N) : iota (unitaryMul A B) = urMul (iota A) (iota B) := by
  apply ur_ext <;> rfl

lemma iota_one : iota (unitaryOne N) = urOne N := by
  apply ur_ext <;> rfl

lemma iota_conjPow (b : Bool) (A : UnitaryN N) :
    urMul (cpow N b) (iota A) = urMul (iota (conjPow b A)) (cpow N b) := by
  cases b
  · show urMul (urOne N) (iota A) = urMul (iota A) (urOne N)
    rw [urMul_one, one_urMul]
  · apply ur_ext
    · funext v
      show stdConj (A.toOrth.toFun v) = stdConj (A.toOrth.toFun (stdConj (stdConj v)))
      rw [stdConj_stdConj]
    · rfl

lemma unitaryConj_conj (A : UnitaryN N) : unitaryConj (unitaryConj A) = A := by
  apply unit_ext; funext v
  show stdConj (stdConj (A.toOrth.toFun (stdConj (stdConj v)))) = A.toOrth.toFun v
  rw [stdConj_stdConj, stdConj_stdConj]

lemma conjPow_conjPow (b : Bool) (A : UnitaryN N) : conjPow b (conjPow b A) = A := by
  cases b
  · rfl
  · exact unitaryConj_conj A

lemma conjPow_mul (b : Bool) (A B : UnitaryN N) :
    conjPow b (unitaryMul A B) = unitaryMul (conjPow b A) (conjPow b B) := by
  cases b
  · rfl
  · apply unit_ext; funext v
    show stdConj (A.toOrth.toFun (B.toOrth.toFun (stdConj v))) =
      stdConj (A.toOrth.toFun (stdConj (stdConj (B.toOrth.toFun (stdConj v)))))
    rw [stdConj_stdConj]

lemma conjPow_one (b : Bool) : conjPow b (unitaryOne N) = unitaryOne N := by
  cases b
  · rfl
  · apply unit_ext; funext v
    exact stdConj_stdConj v

lemma conjPow_xor (a b : Bool) (A : UnitaryN N) :
    conjPow (xor a b) A = conjPow a (conjPow b A) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exact (unitaryConj_conj A).symm

lemma conjPow_not (b : Bool) (A : UnitaryN N) :
    conjPow (!b) A = unitaryConj (conjPow b A) := by
  cases b
  · rfl
  · exact (unitaryConj_conj A).symm

section Coc

variable {Y : Type} {P : PrincipalC2Bundle Y} {cov : Cover Y}

lemma proj_tauPow (b : Bool) (x : P.X) : P.proj (tauPow P b x) = P.proj x := by
  cases b
  · rfl
  · exact P.proj_tau x

lemma tauPow_tauPow (b : Bool) (x : P.X) : tauPow P b (tauPow P b x) = x := by
  cases b
  · rfl
  · exact P.tau_invol x

lemma tauPow_xor (a b : Bool) (x : P.X) : tauPow P (xor a b) x = tauPow P a (tauPow P b x) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · exact (P.tau_invol x).symm

lemma tauPow_inj (a b : Bool) (x : P.X) (h : tauPow P a x = tauPow P b x) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h.symm (P.tau_free x)
  · exact absurd h (P.tau_free x)
  · rfl

lemma rval_congr (h : RealCechCocycleU P cov N) (i j : cov.Idx) {x x' : P.X} (e : x = x')
    (hi : P.proj x ∈ cov.U i) (hj : P.proj x ∈ cov.U j) (hi' : P.proj x' ∈ cov.U i)
    (hj' : P.proj x' ∈ cov.U j) : h.val i j x hi hj = h.val i j x' hi' hj' := by
  subst e; rfl

lemma rval_tauPow (h : RealCechCocycleU P cov N) (i j : cov.Idx) (b : Bool) (x : P.X)
    (hi : P.proj x ∈ cov.U i) (hj : P.proj x ∈ cov.U j) (hi' : P.proj (tauPow P b x) ∈ cov.U i)
    (hj' : P.proj (tauPow P b x) ∈ cov.U j) :
    h.val i j (tauPow P b x) hi' hj' = conjPow b (h.val i j x hi hj) := by
  cases b
  · rfl
  · exact h.real_equivar i j x hi hj

lemma urval_congr (g : CechCocycleUR cov N) (i j : cov.Idx) {y y' : Y} (e : y = y')
    (hi : y ∈ cov.U i) (hj : y ∈ cov.U j) (hi' : y' ∈ cov.U i) (hj' : y' ∈ cov.U j) :
    g.val i j y hi hj = g.val i j y' hi' hj' := by
  subst e; rfl

lemma wval_congr (w : CechCocycleC2 cov) (i j : cov.Idx) {y y' : Y} (e : y = y')
    (hi : y ∈ cov.U i) (hj : y ∈ cov.U j) (hi' : y' ∈ cov.U i) (hj' : y' ∈ cov.U j) :
    w.val i j y hi hj = w.val i j y' hi' hj' := by
  subst e; rfl

lemma sec_congr (triv : TrivializedC2Bundle P cov) (i : cov.Idx) {y y' : Y} (e : y = y')
    (hi : y ∈ cov.U i) (hi' : y' ∈ cov.U i) : triv.sec i y hi = triv.sec i y' hi' := by
  subst e; rfl

variable (triv : TrivializedC2Bundle P cov)

lemma memS (i j : cov.Idx) (y : Y) (hi : y ∈ cov.U i) (hj : y ∈ cov.U j) :
    P.proj (triv.sec i y hi) ∈ cov.U j := by
  rw [triv.sec_proj]; exact hj

open Classical in
/-- sheet index -/
noncomputable def bi (i : cov.Idx) (x : P.X) (hi : P.proj x ∈ cov.U i) : Bool :=
  if x = triv.sec i (P.proj x) hi then false else true

lemma bi_spec (i : cov.Idx) (x : P.X) (hi : P.proj x ∈ cov.U i) :
    x = tauPow P (bi triv i x hi) (triv.sec i (P.proj x) hi) := by
  unfold bi
  split_ifs with h
  · exact h
  · rcases P.fiber_trans x (triv.sec i (P.proj x) hi) (triv.sec_proj i _ hi).symm with h' | h'
    · exact absurd h' h
    · exact h'

lemma bi_eq (i : cov.Idx) (x : P.X) (hi : P.proj x ∈ cov.U i) (b : Bool)
    (h : x = tauPow P b (triv.sec i (P.proj x) hi)) : bi triv i x hi = b := by
  have := bi_spec triv i x hi
  exact tauPow_inj _ _ _ (this.symm.trans h)

lemma sec_trans' (i j : cov.Idx) (y : Y) (hi : y ∈ cov.U i) (hj : y ∈ cov.U j) :
    triv.sec j y hj = tauPow P (triv.w.val i j y hi hj) (triv.sec i y hi) :=
  triv.sec_trans i j y hi hj

/-- forward values -/
def fwdV (h : RealCechCocycleU P cov N) (i j : cov.Idx) (y : Y) (hi : y ∈ cov.U i)
    (hj : y ∈ cov.U j) : URGroup N :=
  urMul (iota (h.val i j (triv.sec i y hi) (memS triv i i y hi hi) (memS triv i j y hi hj)))
    (cpow N (triv.w.val i j y hi hj))

lemma fwdV_parity (h : RealCechCocycleU P cov N) (i j : cov.Idx) (y : Y) (hi : y ∈ cov.U i)
    (hj : y ∈ cov.U j) : (fwdV triv h i j y hi hj).parity = triv.w.val i j y hi hj := by
  show xor false (cpow N _).parity = _
  rw [cpow_parity]; exact Bool.false_xor _

lemma hval_sj (h : RealCechCocycleU P cov N) (i j k : cov.Idx) (y : Y) (hi : y ∈ cov.U i)
    (hj : y ∈ cov.U j) (hk : y ∈ cov.U k) :
    h.val j k (triv.sec j y hj) (memS triv j j y hj hj) (memS triv j k y hj hk) =
      conjPow (triv.w.val i j y hi hj)
        (h.val j k (triv.sec i y hi) (memS triv i j y hi hj) (memS triv i k y hi hk)) := by
  rw [rval_congr h j k (sec_trans' triv i j y hi hj) _ _
    (by rw [proj_tauPow]; exact memS triv i j y hi hj)
    (by rw [proj_tauPow]; exact memS triv i k y hi hk)]
  exact rval_tauPow h j k _ _ _ _ _ _

/-- forward cocycle -/
def fwd (h : RealCechCocycleU P cov N) : CechCocycleUR cov N where
  val := fwdV triv h
  diag i y hi := by
    unfold fwdV
    rw [h.diag, triv.w.diag, iota_one]
    exact urMul_one _
  cocycle i j k y hi hj hk := by
    unfold fwdV
    rw [hval_sj triv h i j k y hi hj hk, urMul_assoc, ← urMul_assoc (cpow N _),
      iota_conjPow, conjPow_conjPow, urMul_assoc, cpow_mul, ← urMul_assoc, ← iota_mul,
      h.cocycle, triv.w.cocycle]

lemma xor_self' (b : Bool) : xor b b = false := by cases b <;> rfl

/-- base unitary for backward map -/
noncomputable def uB (g : CechCocycleUR cov N) (i j : cov.Idx) (y : Y) (hi : y ∈ cov.U i)
    (hj : y ∈ cov.U j) : UnitaryN N :=
  toU (urMul (g.val i j y hi hj) (cpow N (triv.w.val i j y hi hj)))

lemma iota_uB (g : CechCocycleUR cov N)
    (hg : ∀ i j y hi hj, (g.val i j y hi hj).parity = triv.w.val i j y hi hj)
    (i j : cov.Idx) (y : Y) (hi : y ∈ cov.U i) (hj : y ∈ cov.U j) :
    iota (uB triv g i j y hi hj) = urMul (g.val i j y hi hj) (cpow N (triv.w.val i j y hi hj)) := by
  apply iota_toU
  show xor (g.val i j y hi hj).parity (cpow N _).parity = false
  rw [hg, cpow_parity, xor_self']

lemma uB_cocycle (g : CechCocycleUR cov N)
    (hg : ∀ i j y hi hj, (g.val i j y hi hj).parity = triv.w.val i j y hi hj)
    (i j k : cov.Idx) (y : Y) (hi : y ∈ cov.U i) (hj : y ∈ cov.U j) (hk : y ∈ cov.U k) :
    unitaryMul (uB triv g i j y hi hj) (conjPow (triv.w.val i j y hi hj) (uB triv g j k y hj hk)) =
      uB triv g i k y hi hk := by
  apply iota_inj
  rw [iota_mul, iota_uB triv g hg, iota_uB triv g hg, urMul_assoc, iota_conjPow,
    conjPow_conjPow, iota_uB triv g hg, ← urMul_assoc, ← urMul_assoc, g.cocycle, urMul_assoc,
    cpow_mul, Bool.xor_comm (triv.w.val j k y hj hk), triv.w.cocycle]

lemma bi_tau (i : cov.Idx) (x : P.X) (hi : P.proj x ∈ cov.U i)
    (hi' : P.proj (P.tau x) ∈ cov.U i) : bi triv i (P.tau x) hi' = !bi triv i x hi := by
  apply bi_eq
  have h1 := bi_spec triv i x hi
  rw [sec_congr triv i (P.proj_tau x) hi' hi]
  conv_lhs => rw [h1]
  cases bi triv i x hi
  · rfl
  · exact P.tau_invol _

/-- backward cocycle -/
noncomputable def bwd (g : CechCocycleUR cov N)
    (hg : ∀ i j y hi hj, (g.val i j y hi hj).parity = triv.w.val i j y hi hj) :
    RealCechCocycleU P cov N where
  val i j x hi hj := conjPow (bi triv i x hi) (uB triv g i j (P.proj x) hi hj)
  diag i x hi := by
    have : uB triv g i i (P.proj x) hi hi = unitaryOne N := by
      unfold uB; rw [g.diag, triv.w.diag]
      show toU (urMul (urOne N) (urOne N)) = unitaryOne N
      rw [urMul_one, ← iota_one, toU_iota]
    rw [this, conjPow_one]
  cocycle i j k x hi hj hk := by
    have hb : bi triv j x hj = xor (bi triv i x hi) (triv.w.val i j (P.proj x) hi hj) := by
      apply bi_eq
      rw [tauPow_xor, sec_trans' triv i j (P.proj x) hi hj, tauPow_tauPow]
      exact bi_spec triv i x hi
    rw [hb, conjPow_xor, ← conjPow_mul, uB_cocycle triv g hg]
  real_equivar i j x hi hj := by
    rw [bi_tau triv i x hi, conjPow_not]
    congr 2
    unfold uB
    rw [urval_congr g i j (P.proj_tau x) _ _ hi hj, wval_congr triv.w i j (P.proj_tau x) _ _ hi hj]

lemma rcoc_ext (h h' : RealCechCocycleU P cov N)
    (e : ∀ i j x hi hj, h.val i j x hi hj = h'.val i j x hi hj) : h = h' := by
  cases h; cases h'
  simp only [RealCechCocycleU.mk.injEq]
  funext i j x hi hj; exact e i j x hi hj

lemma urcoc_ext (g g' : CechCocycleUR cov N)
    (e : ∀ i j y hi hj, g.val i j y hi hj = g'.val i j y hi hj) : g = g' := by
  cases g; cases g'
  simp only [CechCocycleUR.mk.injEq]
  funext i j y hi hj; exact e i j y hi hj

lemma cancel_cpow (A B : URGroup N) (b : Bool) (h : urMul A (cpow N b) = urMul B (cpow N b)) :
    A = B := by
  have := congrArg (fun Z => urMul Z (cpow N b)) h
  simp only [urMul_assoc, cpow_mul, xor_self'] at this
  rw [show cpow N false = urOne N from rfl, urMul_one, urMul_one] at this
  exact this

lemma uB_fwd (h : RealCechCocycleU P cov N) (i j : cov.Idx) (y : Y) (hi : y ∈ cov.U i)
    (hj : y ∈ cov.U j) :
    uB triv (fwd triv h) i j y hi hj =
      h.val i j (triv.sec i y hi) (memS triv i i y hi hi) (memS triv i j y hi hj) := by
  unfold uB
  show toU (urMul (fwdV triv h i j y hi hj) _) = _
  unfold fwdV
  rw [urMul_assoc, cpow_mul, xor_self', show cpow N false = urOne N from rfl, urMul_one,
    toU_iota]

lemma h_at (h : RealCechCocycleU P cov N) (i j : cov.Idx) (x : P.X) (hi : P.proj x ∈ cov.U i)
    (hj : P.proj x ∈ cov.U j) :
    h.val i j x hi hj = conjPow (bi triv i x hi)
      (h.val i j (triv.sec i (P.proj x) hi) (memS triv i i _ hi hi) (memS triv i j _ hi hj)) := by
  rw [← rval_tauPow h i j (bi triv i x hi) _ _ _
    (by rw [← bi_spec triv i x hi]; exact hi) (by rw [← bi_spec triv i x hi]; exact hj)]
  exact rval_congr h i j (bi_spec triv i x hi) _ _ _ _

lemma uB_congr (g : CechCocycleUR cov N) (i j : cov.Idx) {y y' : Y} (e : y = y')
    (hi : y ∈ cov.U i) (hj : y ∈ cov.U j) (hi' : y' ∈ cov.U i) (hj' : y' ∈ cov.U j) :
    uB triv g i j y hi hj = uB triv g i j y' hi' hj' := by
  subst e; rfl

lemma bi_sec (i : cov.Idx) (y : Y) (hi : y ∈ cov.U i) :
    bi triv i (triv.sec i y hi) (memS triv i i y hi hi) = false := by
  apply bi_eq
  exact sec_congr triv i (triv.sec_proj i y hi).symm _ _

/-- the cocycle equivalence -/
noncomputable def cocEquiv : RealCechCocycleU P cov N ≃
    {g : CechCocycleUR cov N // ∀ i j y hi hj,
      (g.val i j y hi hj).parity = triv.w.val i j y hi hj} where
  toFun h := ⟨fwd triv h, fwdV_parity triv h⟩
  invFun g := bwd triv g.1 g.2
  left_inv h := by
    apply rcoc_ext
    intro i j x hi hj
    show conjPow (bi triv i x hi) (uB triv (fwd triv h) i j (P.proj x) hi hj) = _
    rw [uB_fwd, ← h_at]
  right_inv g := by
    apply Subtype.ext
    apply urcoc_ext
    intro i j y hi hj
    show urMul (iota (conjPow (bi triv i (triv.sec i y hi) _) (uB triv g.1 i j _ _ _))) _ = _
    rw [bi_sec, uB_congr triv g.1 i j (triv.sec_proj i y hi) _ _ hi hj]
    show urMul (iota (uB triv g.1 i j y hi hj)) _ = _
    rw [iota_uB triv g.1 g.2, urMul_assoc, cpow_mul, xor_self',
      show cpow N false = urOne N from rfl, urMul_one]

lemma alpha_tauPow (α : ∀ i (x : P.X), P.proj x ∈ cov.U i → UnitaryN N)
    (hα : ∀ i x hi, α i (P.tau x) (by rw [P.proj_tau]; exact hi) = unitaryConj (α i x hi))
    (i : cov.Idx) (b : Bool) (x : P.X) (hi : P.proj x ∈ cov.U i)
    (hi' : P.proj (tauPow P b x) ∈ cov.U i) :
    α i (tauPow P b x) hi' = conjPow b (α i x hi) := by
  cases b
  · rfl
  · exact hα i x hi

lemma alpha_congr (α : ∀ i (x : P.X), P.proj x ∈ cov.U i → UnitaryN N) (i : cov.Idx)
    {x x' : P.X} (e : x = x') (hi : P.proj x ∈ cov.U i) (hi' : P.proj x' ∈ cov.U i) :
    α i x hi = α i x' hi' := by
  subst e; rfl

lemma beta_congr (β : ∀ i (y : Y), y ∈ cov.U i → URGroup N) (i : cov.Idx)
    {y y' : Y} (e : y = y') (hi : y ∈ cov.U i) (hi' : y' ∈ cov.U i) :
    β i y hi = β i y' hi' := by
  subst e; rfl

lemma coh_iff (h₁ h₂ : RealCechCocycleU P cov N) :
    RealCechCohomologous h₁ h₂ ↔
      URCechCohomologous (cocEquiv triv h₁).val (cocEquiv triv h₂).val := by
  constructor
  · rintro ⟨α, hα, hrel⟩
    refine ⟨fun i y hi => iota (α i (triv.sec i y hi) (memS triv i i y hi hi)),
      fun _ _ _ => rfl, ?_⟩
    intro i j y hi hj
    show urMul (fwdV triv h₂ i j y hi hj) _ = urMul _ (fwdV triv h₁ i j y hi hj)
    unfold fwdV
    have e1 : α j (triv.sec j y hj) (memS triv j j y hj hj) =
        conjPow (triv.w.val i j y hi hj) (α j (triv.sec i y hi) (memS triv i j y hi hj)) := by
      rw [alpha_congr α j (sec_trans' triv i j y hi hj) _
        (by rw [proj_tauPow]; exact memS triv i j y hi hj)]
      exact alpha_tauPow α hα j _ _ _ _
    beta_reduce
    rw [e1, urMul_assoc, iota_conjPow, conjPow_conjPow, ← urMul_assoc, ← iota_mul, hrel,
      iota_mul, urMul_assoc]
  · rintro ⟨β, hβ, hrel⟩
    refine ⟨fun i x hi => conjPow (bi triv i x hi) (toU (β i (P.proj x) hi)), ?_, ?_⟩
    · intro i x hi
      show conjPow (bi triv i (P.tau x) _) (toU (β i (P.proj (P.tau x)) _)) = _
      rw [bi_tau triv i x hi, conjPow_not, beta_congr β i (P.proj_tau x) _ hi]
    · intro i j x hi hj
      show unitaryMul _ (conjPow (bi triv j x hj) _) = unitaryMul (conjPow (bi triv i x hi) _) _
      have hb : bi triv j x hj = xor (bi triv i x hi) (triv.w.val i j (P.proj x) hi hj) := by
        apply bi_eq
        rw [tauPow_xor, sec_trans' triv i j (P.proj x) hi hj, tauPow_tauPow]
        exact bi_spec triv i x hi
      rw [hb, h_at triv h₁ i j x hi hj, h_at triv h₂ i j x hi hj, conjPow_xor, ← conjPow_mul,
        ← conjPow_mul]
      congr 1
      apply iota_inj
      apply cancel_cpow _ _ (triv.w.val i j (P.proj x) hi hj)
      have := hrel i j (P.proj x) hi hj
      change urMul (fwdV triv h₂ i j _ hi hj) _ = urMul _ (fwdV triv h₁ i j _ hi hj) at this
      unfold fwdV at this
      rw [iota_mul, iota_mul, iota_toU _ (hβ _ _ _), urMul_assoc (iota _) (iota _) (cpow _ _),
        ← iota_conjPow, ← urMul_assoc, iota_toU _ (hβ _ _ _), urMul_assoc (β _ _ _)]
      exact this

end Coc

lemma ucoc_ext {Y : Type} {cov : Cover Y} (g g' : CechCocycleU cov N)
    (e : ∀ i j y hi hj, g.val i j y hi hj = g'.val i j y hi hj) : g = g' := by
  cases g; cases g'
  simp only [CechCocycleU.mk.injEq]
  funext i j y hi hj; exact e i j y hi hj

/-- parity-false UR cocycles are U cocycles -/
noncomputable def subEquivU {Y : Type} (cov : Cover Y) :
    {g : CechCocycleUR cov N // ∀ i j y hi hj, (g.val i j y hi hj).parity = false} ≃
      CechCocycleU cov N where
  toFun g :=
    { val := fun i j y hi hj => toU (g.1.val i j y hi hj)
      diag := fun i y hi => by
        rw [g.1.diag, ← iota_one, toU_iota]
      cocycle := fun i j k y hi hj hk => by
        apply iota_inj
        rw [iota_mul, iota_toU _ (g.2 _ _ _ _ _), iota_toU _ (g.2 _ _ _ _ _),
          iota_toU _ (g.2 _ _ _ _ _), g.1.cocycle] }
  invFun c :=
    ⟨{ val := fun i j y hi hj => iota (c.val i j y hi hj)
       diag := fun i y hi => by rw [c.diag, iota_one]
       cocycle := fun i j k y hi hj hk => by rw [← iota_mul, c.cocycle] },
     fun _ _ _ _ _ => rfl⟩
  left_inv g := by
    apply Subtype.ext
    apply urcoc_ext
    intro i j y hi hj
    exact iota_toU _ (g.2 _ _ _ _ _)
  right_inv c := by
    apply ucoc_ext
    intro i j y hi hj
    exact toU_iota _

/-- trivialization from a global section -/
def trivOfSec {Y : Type} (P : PrincipalC2Bundle Y) (cov : Cover Y) (σ : Y → P.X)
    (hσ : ∀ y, P.proj (σ y) = y) : TrivializedC2Bundle P cov where
  sec := fun _ y _ => σ y
  sec_proj := fun _ y _ => hσ y
  w := { val := fun _ _ _ _ _ => false
         diag := fun _ _ _ => rfl
         cocycle := fun _ _ _ _ _ _ _ => rfl }
  sec_trans := fun _ _ _ _ _ => rfl

lemma part3b {Y : Type} (P : PrincipalC2Bundle Y) (σ : Y → P.X) (hσ : ∀ y, P.proj (σ y) = y)
    (N : ℕ) (cov : Cover Y) : Nonempty (RealCechCocycleU P cov N ≃ CechCocycleU cov N) :=
  ⟨(cocEquiv (trivOfSec P cov σ hσ)).trans (subEquivU cov)⟩

lemma part2a (hN : 1 ≤ N) : Function.Injective (URGroup.toOrth (N := N)) := by
  intro A B h
  apply ur_ext _ _ (congrArg Orthogonal2N.toFun h)
  by_contra hp
  set T := A.toOrth.toFun with hT
  have hB : ∀ v, B.toOrth.toFun v = T v := fun v => by rw [hT, h]
  have key : ∀ v, stdJ (T v) = -(stdJ (T v)) → T v = 0 := by
    intro v hv; funext k
    have h1 := congrFun hv k
    simp only [stdJ, Pi.neg_apply] at h1
    have h2 : Complex.I * T v k = 0 := by linear_combination h1 / 2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 Complex.I_ne_zero
    · exact h3
  have hall : ∀ v, T v = 0 := by
    intro v
    apply key
    have e1 := A.J_compat v
    have e2 := B.J_compat v
    rw [hB, hB] at e2
    rw [← hT] at e1
    cases hA : A.parity <;> cases hB' : B.parity <;> rw [hA] at e1 <;> rw [hB'] at e2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
    · exact absurd (hA.trans hB'.symm) hp
    · exact e1.symm.trans e2
    · exact e2.symm.trans e1
    · exact absurd (hA.trans hB'.symm) hp
  let v : Fin N → ℂ := fun _ => 1
  have hv : v = 0 := by
    have := A.toOrth.left_inv v
    rw [← hT, hall v, ← hall 0] at this
    exact this.symm.trans (A.toOrth.left_inv 0)
  have := congrFun hv ⟨0, hN⟩
  simp [v] at this

section TC

variable {Y : Type} (P : PrincipalC2Bundle Y)

lemma other_sheet (y : Y) (s x : P.X) (hs : P.proj s = y) (hx : P.proj x = y) (h : x ≠ s) :
    x = P.tau s := by
  rcases P.fiber_trans x s (hx.trans hs.symm) with h' | h'
  · exact absurd h' h
  · exact h'

lemma tc_neg (C : ComplexVecBundle Y) (y : Y) (v : C.Fiber y) :
    letI := C.instAdd y
    C.J y (-v) = -(C.J y v) := by
  letI := C.instAdd y
  exact map_neg (AddMonoidHom.mk' (C.J y) (C.J_add y)) v

open Classical in
/-- twisted bundle from a complex bundle and a section -/
noncomputable def ofComplex (σ : Y → P.X) (hσ : ∀ y, P.proj (σ y) = y) (C : ComplexVecBundle Y) :
    TwistedComplexBundle P where
  Fiber := C.Fiber
  instAdd := C.instAdd
  instMod := C.instMod
  J y x _ v := if x = σ y then C.J y v else @Neg.neg _ (C.instAdd y).toNeg (C.J y v)
  J_add y x _ u v := by
    letI := C.instAdd y
    split_ifs
    · exact C.J_add y u v
    · show -(C.J y (u + v)) = -(C.J y u) + -(C.J y v)
      rw [C.J_add, neg_add]
  J_smul y x _ r v := by
    letI := C.instAdd y
    letI := C.instMod y
    split_ifs
    · exact C.J_smul y r v
    · show -(C.J y (r • v)) = r • -(C.J y v)
      rw [C.J_smul, smul_neg]
  J_sq y x _ v := by
    letI := C.instAdd y
    split_ifs
    · exact C.J_sq y v
    · show -(C.J y (-(C.J y v))) = -v
      rw [tc_neg, C.J_sq, neg_neg]
  J_tau y x hx v := by
    letI := C.instAdd y
    by_cases h : x = σ y
    · have h2 : P.tau x ≠ σ y := by rw [h]; exact P.tau_free (σ y)
      rw [if_neg h2, if_pos h]
    · have h2 : P.tau x = σ y := by
        rw [other_sheet P y (σ y) x (hσ y) hx h, P.tau_invol]
      rw [if_pos h2, if_neg h]
      show C.J y v = -(-(C.J y v))
      rw [neg_neg]

/-- complex bundle from a twisted bundle and a section -/
def toComplex (σ : Y → P.X) (hσ : ∀ y, P.proj (σ y) = y) (V : TwistedComplexBundle P) :
    ComplexVecBundle Y where
  Fiber := V.Fiber
  instAdd := V.instAdd
  instMod := V.instMod
  J y := V.J y (σ y) (hσ y)
  J_add y := V.J_add y _ _
  J_smul y := V.J_smul y _ _
  J_sq y := V.J_sq y _ _

lemma part3a (σ : Y → P.X) (hσ : ∀ y, P.proj (σ y) = y) :
    Nonempty (TwistedComplexBundle P ≃ ComplexVecBundle Y) := by
  classical
  refine ⟨⟨toComplex P σ hσ, ofComplex P σ hσ, ?_, ?_⟩⟩
  · intro V
    cases V with
    | mk Fiber instAdd instMod J J_add J_smul J_sq J_tau =>
      unfold ofComplex toComplex
      simp only [TwistedComplexBundle.mk.injEq, heq_eq_eq, true_and]
      funext y x hx v
      split_ifs with h
      · subst h; rfl
      · have h2 := other_sheet P y (σ y) x (hσ y) hx h
        subst h2
        exact (J_tau y (σ y) (hσ y) v).symm
  · intro C
    cases C with
    | mk Fiber instAdd instMod J J_add J_smul J_sq =>
      unfold ofComplex toComplex
      simp only [ComplexVecBundle.mk.injEq, heq_eq_eq, true_and]
      funext y v
      rw [if_pos trivial]

end TC

section P1

/-- complex structure from J -/
def cplx {F : Type} [AddCommGroup F] [Module ℝ F] (J : F → F)
    (hadd : ∀ u v, J (u + v) = J u + J v) (hsmul : ∀ (r : ℝ) v, J (r • v) = r • J v)
    (hsq : ∀ v, J (J v) = -v) : Module ℂ F where
  smul z v := z.re • v + z.im • J v
  one_smul v := by
    show (1 : ℂ).re • v + (1 : ℂ).im • J v = v
    simp
  mul_smul z w v := by
    show (z * w).re • v + (z * w).im • J v =
      z.re • (w.re • v + w.im • J v) + z.im • J (w.re • v + w.im • J v)
    rw [hadd, hsmul, hsmul, hsq, Complex.mul_re, Complex.mul_im]
    module
  smul_zero z := by
    show z.re • (0 : F) + z.im • J 0 = 0
    have : J 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      have h2 := congrArg (fun t => t - J 0) h
      simpa using h2.symm
    rw [this]; simp
  smul_add z u v := by
    show z.re • (u + v) + z.im • J (u + v) = (z.re • u + z.im • J u) + (z.re • v + z.im • J v)
    rw [hadd]; module
  add_smul z w v := by
    show (z + w).re • v + (z + w).im • J v = (z.re • v + z.im • J v) + (w.re • v + w.im • J v)
    rw [Complex.add_re, Complex.add_im]; module
  zero_smul v := by
    show (0 : ℂ).re • v + (0 : ℂ).im • J v = 0
    simp

variable {Y : Type} {P : PrincipalC2Bundle Y}

instance rvAdd (E : RealVecBundle P) (x : P.X) : AddCommGroup (E.Fiber x) := E.instAdd x
instance rvMod (E : RealVecBundle P) (x : P.X) : Module ℂ (E.Fiber x) := E.instMod x
instance tcAdd (V : TwistedComplexBundle P) (y : Y) : AddCommGroup (V.Fiber y) := V.instAdd y
instance tcMod (V : TwistedComplexBundle P) (y : Y) : Module ℝ (V.Fiber y) := V.instMod y

lemma tc_J_neg (V : TwistedComplexBundle P) (y : Y) (x : P.X) (hx : P.proj x = y) (v : V.Fiber y) :
    V.J y x hx (-v) = -(V.J y x hx v) :=
  map_neg (AddMonoidHom.mk' (V.J y x hx) (V.J_add y x hx)) v

/-- the complex structure on a sheet -/
def sheetMod (V : TwistedComplexBundle P) (x : P.X) : Module ℂ (V.Fiber (P.proj x)) :=
  cplx (V.J (P.proj x) x rfl) (V.J_add _ _ _) (V.J_smul _ _ _) (V.J_sq _ _ _)

lemma castV_add (V : TwistedComplexBundle P) {y y' : Y} (e : y = y') (u v : V.Fiber y) :
    cast (congrArg V.Fiber e) (u + v) = cast (congrArg V.Fiber e) u + cast (congrArg V.Fiber e) v := by
  cases e; rfl

lemma castV_neg (V : TwistedComplexBundle P) {y y' : Y} (e : y = y') (u : V.Fiber y) :
    cast (congrArg V.Fiber e) (-u) = -cast (congrArg V.Fiber e) u := by
  cases e; rfl

lemma castV_smul (V : TwistedComplexBundle P) {y y' : Y} (e : y = y') (r : ℝ) (u : V.Fiber y) :
    cast (congrArg V.Fiber e) (r • u) = r • cast (congrArg V.Fiber e) u := by
  cases e; rfl

lemma castV_J (V : TwistedComplexBundle P) {y y' : Y} (e : y = y') (x : P.X) (hx : P.proj x = y)
    (hx' : P.proj x = y') (u : V.Fiber y) :
    cast (congrArg V.Fiber e) (V.J y x hx u) = V.J y' x hx' (cast (congrArg V.Fiber e) u) := by
  cases e; rfl

/-- R construction -/
noncomputable def Rc (V : TwistedComplexBundle P) : RealVecBundle P where
  Fiber x := V.Fiber (P.proj x)
  instAdd x := V.instAdd (P.proj x)
  instMod x := sheetMod V x
  antilin x v := cast (congrArg V.Fiber (P.proj_tau x).symm) v
  antilin_add x u v := castV_add V (P.proj_tau x).symm u v
  antilin_smul x c v := by
    show cast (congrArg V.Fiber (P.proj_tau x).symm)
        (c.re • v + c.im • V.J (P.proj x) x rfl v) =
      ((starRingEnd ℂ) c).re • cast (congrArg V.Fiber (P.proj_tau x).symm) v +
        ((starRingEnd ℂ) c).im • V.J (P.proj (P.tau x)) (P.tau x) rfl
          (cast (congrArg V.Fiber (P.proj_tau x).symm) v)
    rw [← castV_J V (P.proj_tau x).symm (P.tau x) (P.proj_tau x) rfl,
      V.J_tau (P.proj x) x rfl, castV_add V (P.proj_tau x).symm,
      castV_smul V (P.proj_tau x).symm, castV_smul V (P.proj_tau x).symm,
      castV_neg V (P.proj_tau x).symm,
      Complex.conj_re, Complex.conj_im, neg_smul, smul_neg, neg_neg]
  antilin_invol x v := by
    rw [cast_cast]

/-- fiber index -/
abbrev Fy (P : PrincipalC2Bundle Y) (y : Y) : Type := {x : P.X // P.proj x = y}

/-- tau on fiber index -/
def Fy.tau {y : Y} (s : Fy P y) : Fy P y := ⟨P.tau s.1, (P.proj_tau s.1).trans s.2⟩

lemma antilin_zero (E : RealVecBundle P) (x : P.X) : E.antilin x 0 = 0 :=
  map_zero (AddMonoidHom.mk' (E.antilin x) (E.antilin_add x))

lemma antilin_neg (E : RealVecBundle P) (x : P.X) (v : E.Fiber x) :
    E.antilin x (-v) = -E.antilin x v :=
  map_neg (AddMonoidHom.mk' (E.antilin x) (E.antilin_add x)) v

lemma antilin_add' (E : RealVecBundle P) (x : P.X) (u v : E.Fiber x) :
    E.antilin x (u + v) = E.antilin x u + E.antilin x v := E.antilin_add x u v

lemma antilin_real (E : RealVecBundle P) (x : P.X) (r : ℝ) (v : E.Fiber x) :
    E.antilin x (r • v) = r • E.antilin x v := by
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  have := E.antilin_smul x (r : ℂ) v
  rw [Complex.conj_ofReal] at this
  exact this

lemma antilin_I (E : RealVecBundle P) (x : P.X) (v : E.Fiber x) :
    E.antilin x (Complex.I • v) = -(Complex.I • E.antilin x v) := by
  have := E.antilin_smul x Complex.I v
  rw [Complex.conj_I, neg_smul] at this
  exact this

/-- the compatible families -/
def subQ (E : RealVecBundle P) (y : Y) : Submodule ℝ (∀ s : Fy P y, E.Fiber s.1) where
  carrier := {f | ∀ s : Fy P y, f s.tau = E.antilin s.1 (f s)}
  add_mem' {f g} hf hg s := by
    show f s.tau + g s.tau = E.antilin s.1 (f s + g s)
    rw [hf, hg, antilin_add']; rfl
  zero_mem' s := by
    show (0 : E.Fiber (P.tau s.1)) = E.antilin s.1 0
    rw [antilin_zero]
  smul_mem' r f hf s := by
    show r • f s.tau = E.antilin s.1 (r • f s)
    rw [hf, antilin_real]; rfl

lemma tau_ne_of_eq {y : Y} (s : Fy P y) (x : P.X) (h : s.1 = x) : s.tau.1 ≠ x := by
  show P.tau s.1 ≠ x
  rw [← h]; exact P.tau_free s.1

lemma tau_eq_of_ne {y : Y} (s : Fy P y) (x : P.X) (hx : P.proj x = y) (h : s.1 ≠ x) :
    s.tau.1 = x := by
  show P.tau s.1 = x
  rw [other_sheet P y x s.1 hx s.2 h, P.tau_invol]

open Classical in
/-- twisted J on families -/
noncomputable def Jq (E : RealVecBundle P) (y : Y) (x : P.X) (hx : P.proj x = y)
    (f : subQ E y) : subQ E y :=
  ⟨fun s => if s.1 = x then Complex.I • f.1 s else -(Complex.I • f.1 s), by
    intro s
    beta_reduce
    by_cases h : s.1 = x
    · rw [if_neg (tau_ne_of_eq s x h), if_pos h, f.2 s, antilin_I]; rfl
    · rw [if_pos (tau_eq_of_ne s x hx h), if_neg h, f.2 s, antilin_neg, antilin_I, neg_neg]; rfl⟩

open Classical in
lemma Jq_apply (E : RealVecBundle P) (y : Y) (x : P.X) (hx : P.proj x = y)
    (f : subQ E y) (s : Fy P y) :
    (Jq E y x hx f).1 s = if s.1 = x then Complex.I • f.1 s else -(Complex.I • f.1 s) := by
  rfl

/-- Q construction -/
noncomputable abbrev Qc (E : RealVecBundle P) : TwistedComplexBundle P where
  Fiber y := subQ E y
  instAdd y := inferInstance
  instMod y := inferInstance
  J y x hx f := Jq E y x hx f
  J_add y x hx u v := by
    apply Subtype.ext; funext s
    show (Jq E y x hx (u + v)).1 s = (Jq E y x hx u).1 s + (Jq E y x hx v).1 s
    rw [Jq_apply, Jq_apply, Jq_apply]
    split_ifs
    · exact smul_add _ _ _
    · show -(Complex.I • (u.1 s + v.1 s)) = _
      rw [smul_add, neg_add]
  J_smul y x hx r v := by
    apply Subtype.ext; funext s
    show (Jq E y x hx (r • v)).1 s = r • (Jq E y x hx v).1 s
    rw [Jq_apply, Jq_apply]
    split_ifs
    · show Complex.I • (r • v.1 s) = r • (Complex.I • v.1 s)
      exact smul_comm _ _ _
    · show -(Complex.I • (r • v.1 s)) = r • -(Complex.I • v.1 s)
      rw [smul_comm, smul_neg]
  J_sq y x hx v := by
    apply Subtype.ext; funext s
    show (Jq E y x hx (Jq E y x hx v)).1 s = -(v.1 s)
    rw [Jq_apply, Jq_apply]
    split_ifs
    · rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    · rw [smul_neg, neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
  J_tau y x hx v := by
    apply Subtype.ext; funext s
    show (Jq E y (P.tau x) _ v).1 s = -((Jq E y x hx v).1 s)
    rw [Jq_apply, Jq_apply]
    by_cases h : s.1 = x
    · have : s.1 ≠ P.tau x := by rw [h]; exact (P.tau_free x).symm
      rw [if_neg this, if_pos h]
    · have : s.1 = P.tau x := other_sheet P y x s.1 hx s.2 h
      rw [if_pos this, if_neg h, neg_neg]

open Classical in
/-- extension of a vector to a compatible family -/
noncomputable def extF (E : RealVecBundle P) (x : P.X) (v : E.Fiber x) (s : Fy P (P.proj x)) :
    E.Fiber s.1 :=
  if h : s.1 = x then cast (congrArg E.Fiber h.symm) v
  else cast (congrArg E.Fiber (other_sheet P (P.proj x) x s.1 rfl s.2 h).symm) (E.antilin x v)

lemma extF_self (E : RealVecBundle P) (x : P.X) (v : E.Fiber x) (ha : P.proj x = P.proj x) :
    extF E x v ⟨x, ha⟩ = v := by
  unfold extF; rw [dif_pos rfl, cast_eq]

lemma extF_tau (E : RealVecBundle P) (x : P.X) (v : E.Fiber x)
    (ha : P.proj (P.tau x) = P.proj x) :
    extF E x v ⟨P.tau x, ha⟩ = E.antilin x v := by
  unfold extF; rw [dif_neg (P.tau_free x), cast_eq]

lemma extF_mem (E : RealVecBundle P) (x : P.X) (v : E.Fiber x) :
    extF E x v ∈ subQ E (P.proj x) := by
  intro s
  obtain ⟨a, ha⟩ := s
  by_cases h : a = x
  · subst h
    show extF E a v ⟨P.tau a, _⟩ = E.antilin a (extF E a v ⟨a, ha⟩)
    rw [extF_tau, extF_self]
  · have h2 := other_sheet P (P.proj x) x a rfl ha h
    subst h2
    show extF E x v ⟨P.tau (P.tau x), _⟩ = E.antilin (P.tau x) (extF E x v ⟨P.tau x, ha⟩)
    rw [extF_tau, E.antilin_invol]
    unfold extF
    rw [dif_pos (P.tau_invol x)]

lemma castQ (E : RealVecBundle P) {y y' : Y} (e : y = y') (f : subQ E y) (s : Fy P y') :
    (cast (congrArg (Qc E).Fiber e) f).1 s = f.1 ⟨s.1, s.2.trans e.symm⟩ := by
  cases e; rfl

/-- the first iso -/
noncomputable def iso1 (E : RealVecBundle P) : RealBundleIso (Rc (Qc E)) E where
  toFun x f := f.1 ⟨x, rfl⟩
  invFun x v := ⟨extF E x v, extF_mem E x v⟩
  left_inv x f := by
    change ↥(subQ E (P.proj x)) at f
    apply Subtype.ext; funext s
    obtain ⟨a, ha⟩ := s
    by_cases h : a = x
    · subst h
      exact extF_self E a _ ha
    · have h2 := other_sheet P (P.proj x) x a rfl ha h
      subst h2
      show extF E x (f.1 ⟨x, rfl⟩) ⟨P.tau x, ha⟩ = f.1 ⟨P.tau x, ha⟩
      rw [extF_tau]
      exact (f.2 ⟨x, rfl⟩).symm
  right_inv x v := extF_self E x v rfl
  map_add x u v := rfl
  map_smul x c f := by
    change ↥(subQ E (P.proj x)) at f
    show c.re • f.1 ⟨x, rfl⟩ + c.im • (Jq E (P.proj x) x rfl f).1 ⟨x, rfl⟩ = c • f.1 ⟨x, rfl⟩
    rw [Jq_apply, if_pos rfl, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul,
      Complex.re_add_im]
  map_antilin x f := by
    change (Qc E).Fiber (P.proj x) at f
    exact (castQ E (P.proj_tau x).symm f ⟨P.tau x, rfl⟩).trans (f.2 ⟨x, rfl⟩)

/-- base point -/
noncomputable def pt (P : PrincipalC2Bundle Y) (y : Y) : P.X := Classical.choose (P.proj_surj y)

lemma pt_spec (y : Y) : P.proj (pt P y) = y := Classical.choose_spec (P.proj_surj y)

lemma cplx_smul_def {F : Type} [AddCommGroup F] [Module ℝ F] (J : F → F)
    (hadd : ∀ u v, J (u + v) = J u + J v) (hsmul : ∀ (r : ℝ) v, J (r • v) = r • J v)
    (hsq : ∀ v, J (J v) = -v) (z : ℂ) (v : F) :
    @HSMul.hSMul ℂ F F (@instHSMul _ _ (cplx J hadd hsmul hsq).toSMul) z v =
      z.re • v + z.im • J v := rfl

lemma cplx_I {F : Type} [AddCommGroup F] [Module ℝ F] (J : F → F)
    (hadd : ∀ u v, J (u + v) = J u + J v) (hsmul : ∀ (r : ℝ) v, J (r • v) = r • J v)
    (hsq : ∀ v, J (J v) = -v) (v : F) :
    @HSMul.hSMul ℂ F F (@instHSMul _ _ (cplx J hadd hsmul hsq).toSMul) Complex.I v = J v := by
  rw [cplx_smul_def, Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]

lemma cplx_real {F : Type} [AddCommGroup F] [Module ℝ F] (J : F → F)
    (hadd : ∀ u v, J (u + v) = J u + J v) (hsmul : ∀ (r : ℝ) v, J (r • v) = r • J v)
    (hsq : ∀ v, J (J v) = -v) (r : ℝ) (v : F) :
    @HSMul.hSMul ℂ F F (@instHSMul _ _ (cplx J hadd hsmul hsq).toSMul) (r : ℂ) v = r • v := by
  rw [cplx_smul_def, Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]

lemma I_sheet (V : TwistedComplexBundle P) (x : P.X) (u : (Rc V).Fiber x) :
    Complex.I • u = V.J (P.proj x) x rfl u :=
  cplx_I (F := V.Fiber (P.proj x)) (V.J (P.proj x) x rfl) (V.J_add _ _ _)
    (V.J_smul _ _ _) (V.J_sq _ _ _) u

lemma real_sheet (V : TwistedComplexBundle P) (x : P.X) (r : ℝ) (u : (Rc V).Fiber x) :
    r • u = @HSMul.hSMul ℝ (V.Fiber (P.proj x)) (V.Fiber (P.proj x)) _ r u :=
  cplx_real (F := V.Fiber (P.proj x)) (V.J (P.proj x) x rfl) (V.J_add _ _ _)
    (V.J_smul _ _ _) (V.J_sq _ _ _) r u

/-- evaluation at the base point -/
noncomputable def evalPt (V : TwistedComplexBundle P) (y : Y) (f : subQ (Rc V) y) : V.Fiber y :=
  @cast ((Rc V).Fiber (pt P y)) (V.Fiber y) (congrArg V.Fiber (pt_spec y))
    (f.1 ⟨pt P y, pt_spec y⟩)

lemma castR_add (V : TwistedComplexBundle P) {y : Y} (x : P.X) (e : P.proj x = y)
    (u v : (Rc V).Fiber x) :
    @cast ((Rc V).Fiber x) (V.Fiber y) (congrArg V.Fiber e) (u + v) =
      @cast ((Rc V).Fiber x) (V.Fiber y) (congrArg V.Fiber e) u +
        @cast ((Rc V).Fiber x) (V.Fiber y) (congrArg V.Fiber e) v := by
  cases e; rfl

lemma castR_neg (V : TwistedComplexBundle P) {y : Y} (x : P.X) (e : P.proj x = y)
    (u : (Rc V).Fiber x) :
    @cast ((Rc V).Fiber x) (V.Fiber y) (congrArg V.Fiber e) (-u) =
      -@cast ((Rc V).Fiber x) (V.Fiber y) (congrArg V.Fiber e) u := by
  cases e; rfl

lemma castR_I (V : TwistedComplexBundle P) {y : Y} (x : P.X) (e : P.proj x = y)
    (u : (Rc V).Fiber x) :
    @cast ((Rc V).Fiber x) (V.Fiber y) (congrArg V.Fiber e) (Complex.I • u) =
      V.J y x e (@cast ((Rc V).Fiber x) (V.Fiber y) (congrArg V.Fiber e) u) := by
  cases e; exact I_sheet V x u

lemma castR_real (V : TwistedComplexBundle P) {y : Y} (x : P.X) (e : P.proj x = y) (r : ℝ)
    (u : (Rc V).Fiber x) :
    @cast ((Rc V).Fiber x) (V.Fiber y) (congrArg V.Fiber e) (r • u) =
      r • @cast ((Rc V).Fiber x) (V.Fiber y) (congrArg V.Fiber e) u := by
  cases e; exact real_sheet V x r u

/-- the second iso -/
noncomputable def iso2 (V : TwistedComplexBundle P) : TwistedComplexIso (Qc (Rc V)) V where
  toFun y f := evalPt V y f
  invFun y v := ⟨fun s => cast (congrArg V.Fiber s.2.symm) v, by
    intro s
    exact (cast_cast _ _ v).symm⟩
  left_inv y f := by
    apply Subtype.ext; funext s
    obtain ⟨a, ha⟩ := s
    by_cases h : a = pt P y
    · subst h
      exact (cast_cast _ _ _).trans (cast_eq _ _)
    · have h2 := other_sheet P y (pt P y) a (pt_spec y) ha h
      subst h2
      exact (cast_cast _ _ _).trans (f.2 ⟨pt P y, pt_spec y⟩).symm
  right_inv y v := by
    exact (cast_cast _ _ _).trans (cast_eq _ _)
  map_add y u v := castR_add V (pt P y) (pt_spec y) _ _
  map_smul y r f := castR_real V (pt P y) (pt_spec y) r _
  map_J y x hx f := by
    change ↥(subQ (Rc V) y) at f
    show @cast ((Rc V).Fiber (pt P y)) (V.Fiber y) (congrArg V.Fiber (pt_spec y))
      ((Jq (Rc V) y x hx f).1 ⟨pt P y, pt_spec y⟩) = V.J y x hx (evalPt V y f)
    rw [Jq_apply]
    by_cases h : pt P y = x
    · rw [if_pos h, castR_I V (pt P y) (pt_spec y)]
      subst h
      rfl
    · have h2 := other_sheet P y (pt P y) x (pt_spec y) hx (Ne.symm h)
      subst h2
      rw [if_neg h, castR_neg V (pt P y) (pt_spec y), castR_I V (pt P y) (pt_spec y),
        V.J_tau y (pt P y) (pt_spec y)]
      rfl

lemma part1 (Y : Type) (P : PrincipalC2Bundle Y) :
    ∃ (Q : RealVecBundle P → TwistedComplexBundle P)
      (R : TwistedComplexBundle P → RealVecBundle P),
      (∀ E, Nonempty (RealBundleIso (R (Q E)) E)) ∧
      (∀ V, Nonempty (TwistedComplexIso (Q (R V)) V)) :=
  ⟨Qc, Rc, fun E => ⟨iso1 E⟩, fun V => ⟨iso2 V⟩⟩

end P1

end OMA.S_mo_375819.Pf

open OMA.S_mo_375819 OMA.S_mo_375819.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_375819.main := by
  refine ⟨fun Y P => part1 Y P, fun N hN => ⟨part2a hN, ?_, ?_, ?_⟩,
    fun Y P σ hσ => ⟨part3a P σ hσ, fun N cov => part3b P σ hσ N cov⟩⟩
  · intro b
    cases b
    · exact ⟨urOne N, rfl⟩
    · exact ⟨cU N, rfl⟩
  · exact ⟨{ toFun := fun A => toU A.1
             invFun := fun U => ⟨iota U, rfl⟩
             left_inv := fun A => Subtype.ext (iota_toU _ A.2)
             right_inv := fun U => toU_iota U }⟩
  · intro Y P cov triv
    exact ⟨cocEquiv triv, coh_iff triv⟩
