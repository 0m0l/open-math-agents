import OMAStatements.S_mo_390869
import Mathlib

-- Credit: @pankajarm

namespace X184W5B

open OMA.S_mo_390869
open scoped TensorProduct

variable {V : Type} [CommRing V]

section Tot
variable (D : DoubleCx V)

lemma dc_rfl {p q : ℕ} (h : q = q) (x : D.X p q) : doubleCast D h x = x := rfl

def getL {n : ℕ} (p q : ℕ) (h : p + q = n) : TotTerm D n →ₗ[V] D.X p q :=
  (doubleCast D (by omega : n - p = q)).comp (LinearMap.proj (⟨p, by omega⟩ : Fin (n + 1)))

def get {n : ℕ} (x : TotTerm D n) (p q : ℕ) (h : p + q = n) : D.X p q := getL D p q h x

variable {D}

@[simp] lemma get_add {n : ℕ} (x y : TotTerm D n) (p q : ℕ) (h : p + q = n) :
    get D (x + y) p q h = get D x p q h + get D y p q h := map_add (getL D p q h) x y
@[simp] lemma get_sub {n : ℕ} (x y : TotTerm D n) (p q : ℕ) (h : p + q = n) :
    get D (x - y) p q h = get D x p q h - get D y p q h := map_sub (getL D p q h) x y
@[simp] lemma get_smul {n : ℕ} (a : V) (x : TotTerm D n) (p q : ℕ) (h : p + q = n) :
    get D (a • x) p q h = a • get D x p q h := map_smul (getL D p q h) a x
@[simp] lemma get_zero {n : ℕ} (p q : ℕ) (h : p + q = n) :
    get D (0 : TotTerm D n) p q h = 0 := map_zero (getL D p q h)

lemma tot_ext {n : ℕ} {x y : TotTerm D n} (h : ∀ p q h, get D x p q h = get D y p q h) : x = y := by
  funext p
  exact h p.1 (n - p.1) (by omega)

lemma get_zero_idx {n : ℕ} (x : TotTerm D n) : x ⟨0, Nat.zero_lt_succ n⟩ = get D x 0 n (by omega) := rfl

variable (D) in
def dtot (n : ℕ) (z : TotTerm D n) (p q : ℕ) (h : p + q + 1 = n) : D.X p q :=
  D.dh p q (get D z (p + 1) q (by omega)) + ((-1 : ℤ) ^ p) • D.dv p q (get D z p (q + 1) (by omega))

def Cyc {n : ℕ} (z : TotTerm D n) : Prop := ∀ p q h, dtot D n z p q h = 0

lemma dtot_add {n : ℕ} (x y : TotTerm D n) (p q : ℕ) (h : p + q + 1 = n) :
    dtot D n (x + y) p q h = dtot D n x p q h + dtot D n y p q h := by
  simp only [dtot, get_add, map_add, smul_add]; abel
lemma dtot_sub {n : ℕ} (x y : TotTerm D n) (p q : ℕ) (h : p + q + 1 = n) :
    dtot D n (x - y) p q h = dtot D n x p q h - dtot D n y p q h := by
  simp only [dtot, get_sub, map_sub, smul_sub]; abel
lemma dtot_smul {n : ℕ} (a : V) (x : TotTerm D n) (p q : ℕ) (h : p + q + 1 = n) :
    dtot D n (a • x) p q h = a • dtot D n x p q h := by
  simp only [dtot, get_smul, map_smul, smul_add]; rw [smul_comm]

lemma cyc_sub {n : ℕ} {x y : TotTerm D n} (hx : Cyc x) (hy : Cyc y) : Cyc (x - y) := by
  intro p q h; rw [dtot_sub, hx, hy, sub_zero]
lemma cyc_add {n : ℕ} {x y : TotTerm D n} (hx : Cyc x) (hy : Cyc y) : Cyc (x + y) := by
  intro p q h; rw [dtot_add, hx, hy, add_zero]
lemma cyc_smul {n : ℕ} (a : V) {x : TotTerm D n} (hx : Cyc x) : Cyc (a • x) := by
  intro p q h; rw [dtot_smul, hx, smul_zero]

lemma get_d {n : ℕ} (x : TotTerm D (n + 1)) (p q : ℕ) (h : p + q = n) :
    get D (totDiff D n x) p q h = dtot D (n + 1) x p q (by omega) := by
  obtain rfl : q = n - p := by omega
  rfl

lemma d_sq (n : ℕ) (x : TotTerm D (n + 1 + 1)) : totDiff D n (totDiff D (n + 1) x) = 0 := by
  apply tot_ext
  intro p q h
  simp only [get_d, get_zero, dtot]
  simp only [map_add, map_zsmul, D.dh_dh, D.dv_dv, smul_zero, add_zero, zero_add, D.comm]
  rw [pow_succ]
  simp

lemma cyc_d (n : ℕ) (x : TotTerm D (n + 1)) : Cyc (totDiff D n x) := by
  intro p q h
  subst h
  rw [← get_d (h := by omega), d_sq, get_zero]

lemma cyc_succ {n : ℕ} (z : TotTerm D (n + 1)) : Cyc z ↔ totDiff D n z = 0 := by
  constructor
  · intro hz; apply tot_ext; intro p q h; rw [get_d, hz, get_zero]
  · intro hz p q h; rw [← get_d (h := by omega), hz, get_zero]

lemma cyc_zero (z : TotTerm D 0) : Cyc z := by
  intro p q h; omega

def castX {p q p' q' : ℕ} (hp : p = p') (hq : q = q') (y : D.X p q) : D.X p' q' := by
  subst hp; subst hq; exact y

lemma dc_castX {p q q' : ℕ} (hq : q = q') (h : q' = q) (y : D.X p q) :
    doubleCast D h (castX rfl hq y) = y := by
  subst hq; rfl

def sing {n : ℕ} (p q : ℕ) (_h : p + q = n) (y : D.X p q) : TotTerm D n :=
  fun p' => if e : p'.1 = p then castX e.symm (by omega) y else 0

lemma get_sing_same {n : ℕ} (p q : ℕ) (h : p + q = n) (y : D.X p q) (h' : p + q = n) :
    get D (sing p q h y) p q h' = y := by
  subst h
  show doubleCast D _ (sing p q rfl y ⟨p, _⟩) = y
  unfold sing
  rw [dif_pos rfl]
  exact dc_castX _ _ y

lemma get_sing_ne {n : ℕ} (p q : ℕ) (h : p + q = n) (y : D.X p q) (p' q' : ℕ) (h' : p' + q' = n)
    (hne : p' ≠ p) : get D (sing p q h y) p' q' h' = 0 := by
  show doubleCast D _ (sing p q h y ⟨p', _⟩) = 0
  simp only [sing, dif_neg hne]
  exact map_zero _

lemma dtot_sing_lt {n j q : ℕ} (h : (j + 1) + q = n) (y : D.X (j + 1) q) (p q' : ℕ)
    (h' : p + q' + 1 = n) (hp : p < j) : dtot D n (sing (j + 1) q h y) p q' h' = 0 := by
  simp only [dtot]
  rw [get_sing_ne _ _ _ _ _ _ _ (by omega), get_sing_ne _ _ _ _ _ _ _ (by omega)]
  simp

lemma dtot_sing_eq {n j q : ℕ} (h : (j + 1) + q = n) (y : D.X (j + 1) q) (h' : j + q + 1 = n) :
    dtot D n (sing (j + 1) q h y) j q h' = D.dh j q y := by
  simp only [dtot]
  rw [get_sing_same, get_sing_ne _ _ _ _ _ _ _ (by omega)]
  simp

end Tot

lemma ideal_trick (m : Ideal V) (hm : m * m = m) (P : V → Prop)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hmul : ∀ a ∈ m, ∀ b ∈ m, P (a * b)) :
    ∀ ε ∈ m, P ε := by
  intro ε hε
  rw [← hm] at hε
  exact Submodule.mul_induction_on hε hmul hadd

section Assembly
variable (R : RowAugDoubleCx V) (m : Ideal V) (hm : m * m = m)
  (hrow : ∀ q, IsAlmostAcyclic m (rowAugCx R q))
include hm hrow

lemma kill (n : ℕ) : ∀ k j, j + k = n + 1 → ∀ z : TotTerm R.D n, Cyc z →
    (∀ p q h, p < j → get R.D z p q h = 0) → R.aug n (get R.D z 0 n (by omega)) = 0 →
    ∀ ε ∈ m, ∃ c : TotTerm R.D (n + 1), totDiff R.D n c = ε • z := by
  intro k
  induction k with
  | zero =>
    intro j hj z _ hz _ ε _
    refine ⟨0, ?_⟩
    have : z = 0 := tot_ext (fun p q h => by rw [hz p q h (by omega), get_zero])
    rw [this, smul_zero, map_zero]
  | succ k ih =>
    intro j hj z hc hz ha
    apply ideal_trick m hm
    · rintro a b ⟨c1, h1⟩ ⟨c2, h2⟩
      exact ⟨c1 + c2, by rw [map_add, h1, h2, add_smul]⟩
    intro e1 he1 e2 he2
    have hy : ∃ y : R.D.X (j + 1) (n - j), R.D.dh j (n - j) y = e2 • get R.D z j (n - j) (by omega) := by
      cases j with
      | zero => exact (hrow (n - 0)).2.1 e2 he2 _ ha
      | succ j' =>
        have h0 := hc j' (n - (j' + 1)) (by omega)
        simp only [dtot] at h0
        rw [hz j' _ _ (by omega)] at h0
        simp only [map_zero, smul_zero, add_zero] at h0
        exact (hrow _).2.2 j' e2 he2 _ h0
    obtain ⟨y, hy⟩ := hy
    have hv : ∀ p q h, p < j + 1 →
        get R.D (e2 • z - totDiff R.D n (sing (j + 1) (n - j) (by omega) y)) p q h = 0 := by
      intro p q h hp
      rw [get_sub, get_smul, get_d]
      rcases Nat.lt_or_ge p j with hpj | hpj
      · rw [hz p q h hpj, dtot_sing_lt]
        · simp
        · exact hpj
      · obtain rfl : p = j := by omega
        obtain rfl : q = n - p := by omega
        rw [dtot_sing_eq, hy, sub_self]
    have hav : R.aug n (get R.D (e2 • z - totDiff R.D n (sing (j + 1) (n - j) (by omega) y)) 0 n (by omega)) = 0 := by
      rw [get_sub, get_smul, get_d, map_sub, map_smul, ha, smul_zero, zero_sub, neg_eq_zero]
      simp only [dtot]
      rw [get_sing_ne _ _ _ _ 0 _ _ (by omega)]
      simp [R.aug_dh]
    obtain ⟨c', hc'⟩ := ih (j + 1) (by omega) (e2 • z - totDiff R.D n (sing (j + 1) (n - j) (by omega) y))
      (cyc_sub (cyc_smul e2 hc) (cyc_d n _)) hv hav e1 he1
    refine ⟨c' + e1 • sing (j + 1) (n - j) (by omega) y, ?_⟩
    rw [map_add, hc', map_smul, smul_sub, smul_smul, sub_add_cancel]

lemma lift (n : ℕ) : ∀ k j, j + k = n + 1 → ∀ z : TotTerm R.D (n + 1),
    (∀ p q h, p < j → get R.D (totDiff R.D n z) p q h = 0) →
    R.B.d n (R.aug (n + 1) (get R.D z 0 (n + 1) (by omega))) = 0 →
    ∀ ε ∈ m, ∃ z' : TotTerm R.D (n + 1), totDiff R.D n z' = 0 ∧
      R.aug (n + 1) (get R.D z' 0 (n + 1) (by omega)) = ε • R.aug (n + 1) (get R.D z 0 (n + 1) (by omega)) := by
  intro k
  induction k with
  | zero =>
    intro j hj z hz _ ε _
    refine ⟨ε • z, ?_, ?_⟩
    · have : totDiff R.D n z = 0 := tot_ext (fun p q h => by rw [hz p q h (by omega), get_zero])
      rw [map_smul, this, smul_zero]
    · rw [get_smul, map_smul]
  | succ k ih =>
    intro j hj z hz ha
    apply ideal_trick m hm
    · rintro a b ⟨z1, h1, h1'⟩ ⟨z2, h2, h2'⟩
      exact ⟨z1 + z2, by rw [map_add, h1, h2, add_zero], by rw [get_add, map_add, h1', h2', add_smul]⟩
    intro e1 he1 e2 he2
    have hy : ∃ y : R.D.X (j + 1) (n - j),
        R.D.dh j (n - j) y = e2 • get R.D (totDiff R.D n z) j (n - j) (by omega) := by
      cases j with
      | zero =>
        refine (hrow (n - 0)).2.1 e2 he2 _ ?_
        show R.aug n (get R.D (totDiff R.D n z) 0 n _) = 0
        rw [get_d]
        simp only [dtot, map_add, R.aug_dh, pow_zero, one_smul, zero_add, ← R.aug_dv]
        exact ha
      | succ j' =>
        have h0 := cyc_d n z j' (n - (j' + 1)) (by omega)
        simp only [dtot] at h0
        rw [hz j' _ _ (by omega)] at h0
        simp only [map_zero, smul_zero, add_zero] at h0
        exact (hrow _).2.2 j' e2 he2 _ h0
    obtain ⟨y, hy⟩ := hy
    have hs0 : get R.D (sing (j + 1) (n - j) (by omega) y : TotTerm R.D (n + 1)) 0 (n + 1) (by omega) = 0 :=
      get_sing_ne _ _ _ _ _ _ _ (by omega)
    have hv : ∀ p q h, p < j + 1 →
        get R.D (totDiff R.D n (e2 • z - sing (j + 1) (n - j) (by omega) y)) p q h = 0 := by
      intro p q h hp
      rw [map_sub, map_smul, get_sub, get_smul, get_d (x := sing _ _ _ y)]
      rcases Nat.lt_or_ge p j with hpj | hpj
      · rw [hz p q h hpj, dtot_sing_lt]
        · simp
        · exact hpj
      · obtain rfl : p = j := by omega
        obtain rfl : q = n - p := by omega
        rw [dtot_sing_eq, hy, sub_self]
    have hav : R.B.d n (R.aug (n + 1) (get R.D (e2 • z - sing (j + 1) (n - j) (by omega) y) 0 (n + 1)
        (by omega))) = 0 := by
      rw [get_sub, get_smul, hs0, sub_zero, map_smul, map_smul, ha, smul_zero]
    obtain ⟨z'', hz'', ha''⟩ := ih (j + 1) (by omega) (e2 • z - sing (j + 1) (n - j) (by omega) y) hv hav e1 he1
    refine ⟨z'', hz'', ?_⟩
    rw [ha'', get_sub, get_smul, hs0, sub_zero, map_smul, smul_smul]

omit hm hrow in
lemma d_sq' (D : DoubleCx V) : ∀ n x, totDiff D n (totDiff D (n + 1) x) = 0 := fun n x => d_sq n x

omit hm hrow in
def augMap (n : ℕ) : TotTerm R.D n →ₗ[V] R.B.X n where
  toFun x := R.aug n (x ⟨0, Nat.zero_lt_succ n⟩)
  map_add' x y := map_add (R.aug n) (x ⟨0, Nat.zero_lt_succ n⟩) (y ⟨0, Nat.zero_lt_succ n⟩)
  map_smul' a x := map_smul (R.aug n) a (x ⟨0, Nat.zero_lt_succ n⟩)

omit hm hrow in
def phiMap : ChainMap { X := TotTerm R.D, d := totDiff R.D, d_comp_d := d_sq' R.D } R.B where
  f := augMap R
  comm := by
    intro n x
    show R.B.d n (R.aug (n + 1) (get R.D x 0 (n + 1) (by omega))) =
      R.aug n (get R.D (totDiff R.D n x) 0 n (by omega))
    rw [get_d]
    simp only [dtot, map_add, R.aug_dh, pow_zero, one_smul, zero_add, R.aug_dv]

lemma assembly : IsAlmostQuasiIso m (phiMap R) := by
  intro n
  constructor
  · intro z hz b hb
    have hc : Cyc z := by
      cases n with
      | zero => exact cyc_zero z
      | succ n => exact (cyc_succ z).2 hz
    have hb' : R.aug n (get R.D z 0 n (by omega)) = R.B.d n b := hb
    apply ideal_trick m hm
    · rintro a b ⟨c1, h1⟩ ⟨c2, h2⟩
      exact ⟨c1 + c2, by rw [map_add, h1, h2, add_smul]⟩
    intro e1 he1 e2 he2
    obtain ⟨x, hx'⟩ : ∃ x : R.D.X 0 (n + 1), R.aug (n + 1) x = e2 • b := (hrow (n + 1)).1 e2 he2 b
    have hav : R.aug n (get R.D (e2 • z - totDiff R.D n (sing 0 (n + 1) (by omega) x)) 0 n (by omega)) = 0 := by
      rw [get_sub, get_smul, get_d, map_sub, map_smul, hb']
      simp only [dtot]
      rw [get_sing_ne _ _ _ _ (0 + 1) _ _ (by omega), get_sing_same]
      simp only [map_zero, zero_add, pow_zero, one_smul, ← R.aug_dv, hx', map_smul, sub_self]
    obtain ⟨c', hc'⟩ := kill R m hm hrow n (n + 1) 0 (by omega) _
      (cyc_sub (cyc_smul e2 hc) (cyc_d n _)) (fun p q h hp => by omega) hav e1 he1
    refine ⟨c' + e1 • sing 0 (n + 1) (by omega) x, ?_⟩
    show totDiff R.D n _ = _
    rw [map_add, hc', map_smul, smul_sub, smul_smul, sub_add_cancel]
  · intro w hw ε hε
    cases n with
    | zero =>
      obtain ⟨x, hx⟩ : ∃ x : R.D.X 0 0, R.aug 0 x = ε • w := (hrow 0).1 ε hε w
      refine ⟨sing 0 0 rfl x, trivial, 0, ?_⟩
      rw [map_zero, add_zero]
      show R.aug 0 (get R.D (sing 0 0 rfl x) 0 0 rfl) = ε • w
      rw [get_sing_same]; exact hx
    | succ n =>
      have hw' : R.B.d n w = 0 := hw
      revert ε
      apply ideal_trick m hm
      · rintro a b ⟨z1, h1, b1, h1'⟩ ⟨z2, h2, b2, h2'⟩
        refine ⟨z1 + z2, ?_, b1 + b2, ?_⟩
        · show totDiff R.D n (z1 + z2) = 0
          rw [map_add, show totDiff R.D n z1 = 0 from h1, show totDiff R.D n z2 = 0 from h2, add_zero]
        · rw [map_add, map_add, add_smul, ← h1', ← h2']; abel
      intro e1 he1 e2 he2
      obtain ⟨x, hx'⟩ : ∃ x : R.D.X 0 (n + 1), R.aug (n + 1) x = e2 • w := (hrow (n + 1)).1 e2 he2 w
      have hs : get R.D (sing 0 (n + 1) (Nat.zero_add _) x : TotTerm R.D (n + 1)) 0 (n + 1) (by omega) = x :=
        get_sing_same _ _ _ _ _
      obtain ⟨z'', hz'', ha''⟩ := lift R m hm hrow n (n + 1) 0 (by omega) (sing 0 (n + 1) (Nat.zero_add _) x)
        (fun p q h hp => by omega) (by rw [hs, hx', map_smul, hw', smul_zero]) e1 he1
      refine ⟨z'', hz'', 0, ?_⟩
      rw [map_zero, add_zero]
      show R.aug (n + 1) (get R.D z'' 0 (n + 1) (by omega)) = _
      rw [ha'', hs, hx', smul_smul]

end Assembly

section Transpose
variable {D D' : DoubleCx V} (f : ∀ p q, D.X p q →ₗ[V] D'.X q p)

def tpsi (n : ℕ) : TotTerm D n →ₗ[V] TotTerm D' n where
  toFun x := fun a => ((-1 : ℤ) ^ ((n - a.1) * a.1)) • f (n - a.1) a.1 (get D x (n - a.1) a.1 (by omega))
  map_add' x y := by funext a; simp only [get_add, map_add, smul_add, Pi.add_apply]
  map_smul' c x := by
    funext a; simp only [get_smul, map_smul, Pi.smul_apply, RingHom.id_apply]; rw [smul_comm]

lemma get_tpsi {n : ℕ} (x : TotTerm D n) (a b : ℕ) (h : a + b = n) :
    get D' (tpsi f n x) a b h = ((-1 : ℤ) ^ (b * a)) • f b a (get D x b a (by omega)) := by
  obtain rfl : b = n - a := by omega
  rfl

lemma neg_one_pow_aux (a b : ℕ) : ((-1 : ℤ) ^ a) * (-1 : ℤ) ^ ((b + 1) * a) = (-1 : ℤ) ^ (b * a) := by
  rw [← pow_add, show a + (b + 1) * a = b * a + 2 * a by ring, pow_add, pow_mul]; simp

lemma tpsi_comm (hf1 : ∀ p q x, f p q (D.dh p q x) = D'.dv q p (f (p + 1) q x))
    (hf2 : ∀ p q x, f p q (D.dv p q x) = D'.dh q p (f p (q + 1) x)) (n : ℕ) (x : TotTerm D (n + 1)) :
    totDiff D' n (tpsi f (n + 1) x) = tpsi f n (totDiff D n x) := by
  apply tot_ext
  intro a b h
  rw [get_d, get_tpsi, get_d]
  simp only [dtot, get_tpsi, map_add, map_zsmul, hf1, hf2, smul_add, smul_smul]
  rw [add_comm]
  congr 2
  · rw [neg_one_pow_aux]
  · rw [← pow_add]; ring_nf

def ChainMap.comp' {C1 C2 C3 : ChainCx V} (φ : ChainMap C2 C3) (ψ : ChainMap C1 C2) : ChainMap C1 C3 where
  f n := (φ.f n).comp (ψ.f n)
  comm n x := by simp only [LinearMap.comp_apply, φ.comm, ψ.comm]

lemma aqi_comp {m : Ideal V} {C1 C2 C3 : ChainCx V} (φ : ChainMap C2 C3) (ψ : ChainMap C1 C2)
    (χ : ChainMap C2 C1) (h1 : ∀ n x, χ.f n (ψ.f n x) = x) (h2 : ∀ n x, ψ.f n (χ.f n x) = x)
    (hφ : IsAlmostQuasiIso m φ) : IsAlmostQuasiIso m (ChainMap.comp' φ ψ) := by
  intro n
  constructor
  · intro z hz b hb ε hε
    have hz' : IsCycle C2 n (ψ.f n z) := by
      cases n with
      | zero => trivial
      | succ n =>
        show C2.d n (ψ.f (n + 1) z) = 0
        rw [ψ.comm]; rw [show C1.d n z = 0 from hz, map_zero]
    obtain ⟨c', hc'⟩ := (hφ n).1 (ψ.f n z) hz' b hb ε hε
    refine ⟨χ.f (n + 1) c', ?_⟩
    rw [χ.comm, hc', map_smul, h1]
  · intro w hw ε hε
    obtain ⟨z', hz', b, hb⟩ := (hφ n).2 w hw ε hε
    refine ⟨χ.f n z', ?_, b, ?_⟩
    · cases n with
      | zero => trivial
      | succ n =>
        show C1.d n (χ.f (n + 1) z') = 0
        rw [χ.comm]; rw [show C2.d n z' = 0 from hz', map_zero]
    · show φ.f n (ψ.f n (χ.f n z')) + _ = _
      rw [h2]; exact hb

end Transpose

section Tensor
variable (P F : AugChainCx V)

noncomputable def fcomm (p q : ℕ) : (tensorRowAug P F).D.X p q →ₗ[V] (tensorRowAug F P).D.X q p :=
  (TensorProduct.comm V (P.C.X p) (F.C.X q)).toLinearMap

lemma fcomm_dh (p q : ℕ) (x : (tensorRowAug P F).D.X (p + 1) q) :
    fcomm P F p q ((tensorRowAug P F).D.dh p q x) = (tensorRowAug F P).D.dv q p (fcomm P F (p + 1) q x) := by
  show (TensorProduct.comm V (P.C.X p) (F.C.X q)) (((P.C.d p).rTensor (F.C.X q)) x) =
    ((P.C.d p).lTensor (F.C.X q)) ((TensorProduct.comm V (P.C.X (p + 1)) (F.C.X q)) x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

lemma fcomm_dv (p q : ℕ) (x : (tensorRowAug P F).D.X p (q + 1)) :
    fcomm P F p q ((tensorRowAug P F).D.dv p q x) = (tensorRowAug F P).D.dh q p (fcomm P F p (q + 1) x) := by
  show (TensorProduct.comm V (P.C.X p) (F.C.X q)) (((F.C.d q).lTensor (P.C.X p)) x) =
    ((F.C.d q).rTensor (P.C.X p)) ((TensorProduct.comm V (P.C.X p) (F.C.X (q + 1))) x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

lemma fcomm_fcomm (p q : ℕ) (x : (tensorRowAug P F).D.X p q) : fcomm F P q p (fcomm P F p q x) = x := by
  show (TensorProduct.comm V (F.C.X q) (P.C.X p)) ((TensorProduct.comm V (P.C.X p) (F.C.X q)) x) = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp only [map_add, ha, hb]

lemma tpsi_tpsi (n : ℕ) (x : TotTerm (tensorRowAug P F).D n) :
    tpsi (fcomm F P) n (tpsi (fcomm P F) n x) = x := by
  apply tot_ext
  intro a b h
  rw [get_tpsi, get_tpsi, map_zsmul, smul_smul, fcomm_fcomm, ← pow_add,
    show b * a + a * b = 2 * (a * b) by ring, pow_mul]
  simp

noncomputable def psiCM : ChainMap
    { X := TotTerm (tensorRowAug P F).D, d := totDiff (tensorRowAug P F).D, d_comp_d := d_sq' _ }
    { X := TotTerm (tensorRowAug F P).D, d := totDiff (tensorRowAug F P).D, d_comp_d := d_sq' _ } where
  f := tpsi (fcomm P F)
  comm n x := tpsi_comm (fcomm P F) (fcomm_dh P F) (fcomm_dv P F) n x

end Tensor

theorem part1 : ∀ {V : Type} [CommRing V] (m : Ideal V), m * m = m →
      (∀ k : ℕ, m ^ (k + 1) = m) ∧
      (∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
        [Module V A] [Module V B] [Module V C]
        (i : A →ₗ[V] B) (p : B →ₗ[V] C),
        (∀ x : B, p x = 0 → ∃ a : A, i a = x) →
        IsAlmostZero m A → IsAlmostZero m C → IsAlmostZero m B) := by
  intro V _ m hm
  refine ⟨fun k => ?_, ?_⟩
  · induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hm]
  · intro A B C _ _ _ _ _ _ i p hex hA hC ε hε x
    revert ε
    apply ideal_trick m hm (fun ε => ε • x = 0)
    · intro a b ha hb; rw [add_smul, ha, hb, add_zero]
    · intro a ha b hb
      obtain ⟨a', ha'⟩ := hex (b • x) (by rw [map_smul, hC b hb (p x)])
      rw [mul_smul, ← ha', ← map_smul, hA a ha a', map_zero]

theorem part2 : ∀ {V : Type} [CommRing V] (m : Ideal V), m * m = m →
      ∀ (R : RowAugDoubleCx V),
        (∀ q, IsAlmostAcyclic m (rowAugCx R q)) →
        ∃ (h : ∀ n x, totDiff R.D n (totDiff R.D (n + 1) x) = 0),
          ∃ (φ : ChainMap { X := TotTerm R.D, d := totDiff R.D, d_comp_d := h } R.B),
            (∀ n x, φ.f n x = R.aug n (x ⟨0, Nat.zero_lt_succ n⟩)) ∧
            IsAlmostQuasiIso m φ := by
  intro V _ m hm R hrow
  exact ⟨d_sq' R.D, phiMap R, fun n x => rfl, assembly R m hm hrow⟩

theorem part3 : ∀ {V : Type} [CommRing V] (m : Ideal V), m * m = m →
      ∀ (P F : AugChainCx V),
        (∀ q, IsAlmostAcyclic m (augTensorRight P (F.C.X q))) →
        (∀ p, IsAlmostAcyclic m (augTensorRight F (P.C.X p))) →
        ∃ (h : ∀ n x, totDiff (tensorRowAug P F).D n (totDiff (tensorRowAug P F).D (n + 1) x) = 0),
          let T : ChainCx V := { X := TotTerm (tensorRowAug P F).D, d := totDiff (tensorRowAug P F).D, d_comp_d := h }
          ∃ (φ₁ : ChainMap T (leftTensorCx P.M F.C))
            (φ₂ : ChainMap T (leftTensorCx F.M P.C)),
            IsAlmostQuasiIso m φ₁ ∧ IsAlmostQuasiIso m φ₂ := by
  intro V _ m hm P F h1 h2
  refine ⟨d_sq' _, phiMap (tensorRowAug P F), ChainMap.comp' (phiMap (tensorRowAug F P)) (psiCM P F),
    assembly (tensorRowAug P F) m hm h1, ?_⟩
  exact aqi_comp _ _ (psiCM F P) (fun n x => tpsi_tpsi P F n x) (fun n x => tpsi_tpsi F P n x)
    (assembly (tensorRowAug F P) m hm h2)

end X184W5B

theorem OMA.solution : type_of% @OMA.S_mo_390869.main :=
  ⟨X184W5B.part1, X184W5B.part2, X184W5B.part3⟩
