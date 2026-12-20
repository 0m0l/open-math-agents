import OMAStatements.S_mo_380244
import Mathlib

-- Problem: mo-380244
-- Upstream: https://mathoverflow.net/questions/380244
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_380244 Finset
namespace OMA.Aux_mo_380244
variable {n : ℕ}

lemma roots (f : Fin n → Fin n → ℚ) :
    (∏ p ∈ posRoots n, f p.1 p.2) = ∏ i, ∏ j ∈ Ioi i, f i j := by
  rw [← prod_fiberwise _ Prod.fst]
  refine prod_congr rfl fun i _ => Eq.symm ?_
  apply prod_bij (fun j _ => (i,j))
  · simp [posRoots]
  · simp
  · rintro ⟨a,b⟩ h
    simp [posRoots] at h
    obtain ⟨hab,rfl⟩ := h
    exact ⟨b, mem_Ioi.mpr hab, rfl⟩
  · simp

lemma spec (l : Fin n → ℕ) (z : Fin n → ℚ) (hz : ∀ i, z i ≠ 0) :
    macdonaldSum 0 l z = schurVal l z := by
  unfold macdonaldSum schurVal weylAlternant
  rw [Finset.sum_div]
  refine sum_congr rfl fun w _ => ?_
  have hd : weylDenom (z ∘ w) = permSignQ w * weylDenom z := by
    unfold weylDenom permSignQ
    rw [roots (fun i j => (z ∘ w) i - (z ∘ w) j), roots (fun i j => z i - z j)]
    exact w.prod_Ioi_comp_eq_sign_mul_prod (f := fun i j => z i - z j)
      (fun i j => (neg_sub _ _).symm)
  have he (i j : Fin n) :
      (1 - 0 * (z (w j) / z (w i))) / (1 - z (w j) / z (w i)) =
      z (w i) / (z (w i) - z (w j)) := by
    rw [one_sub_div (hz (w i))]
    simp [div_div_eq_mul_div]
  have hp : (∏ p ∈ posRoots n, z (w p.1)) = ∏ i, z (w i) ^ rhoWeight n i := by
    rw [roots (fun i _ => z (w i))]
    simp [Fin.card_Ioi, rhoWeight]
  simp_rw [he, pow_add]
  rw [prod_div_distrib, hp, prod_mul_distrib]
  change _ * (_ / weylDenom (z ∘ w)) = _
  rw [hd, div_mul_eq_div_div, div_eq_mul_inv _ (permSignQ w)]
  have hs : (permSignQ w)⁻¹ = permSignQ w := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h|h <;> simp [permSignQ,h]
  rw [hs]
  ring

lemma symmM (l : Fin n → ℕ) (z : Fin n → ℚ) (σ : Equiv.Perm (Fin n)) (t : ℚ) :
    macdonaldSum t l (z ∘ σ) = macdonaldSum t l z := by
  unfold macdonaldSum
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)

lemma limW (l : Fin n → ℕ) (z : Fin n → ℚ) (ε : ℚ) (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ q : ℕ, N ≤ q →
      |whittakerCS (1 / (q : ℚ)) l z - schurVal l z| < ε := by
  have hc : Continuous (fun t => whittakerCS t l z) := by
    unfold whittakerCS csDeformedDenom
    fun_prop
  have ht := hc.continuousAt.tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℚ))
  have ha := (ht.sub_const (schurVal l z)).abs
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
    (ha.eventually (gt_mem_nhds (a := ε) (by simpa [whittakerCS,csDeformedDenom] using he)))
  exact ⟨N+1, by omega, fun q hq => hN q (by omega)⟩

def op (B : ℚ → ℚ → ℚ) (a b : Fin n) (f : (Fin n → ℚ) → ℚ) (z : Fin n → ℚ) :=
  B (z a) (z b) * f z + (1 - B (z a) (z b)) * f (z ∘ Equiv.swap a b)

lemma twice (z : Fin n → ℚ) (a b : Fin n) :
    (z ∘ Equiv.swap a b) ∘ Equiv.swap a b = z := by
  ext i
  simp

lemma quad (B : ℚ → ℚ → ℚ) (c : ℚ)
    (h : ∀ x y, x ≠ y → B y x = c - B x y)
    (a b : Fin n) (f : (Fin n → ℚ) → ℚ) (z : Fin n → ℚ) (hne : z a ≠ z b) :
    op B a b (op B a b f) z = c * op B a b f z + (1-c) * f z := by
  simp only [op, twice, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [h _ _ hne]
  ring

lemma alg (u v w c e a b d g k : ℚ) (h : u*v = w*(u+v-c)) :
    u*(v*(u*e+(1-u)*a)+(1-v)*(w*b+(1-w)*g)) +
    (1-u)*(w*((c-u)*a+(1-(c-u))*e)+(1-w)*(v*d+(1-v)*k)) =
    v*(u*(v*e+(1-v)*b)+(1-u)*(w*a+(1-w)*d)) +
    (1-v)*(w*((c-v)*b+(1-(c-v))*e)+(1-w)*(u*g+(1-u)*k)) := by
  linear_combination ((u-v)*e + (1-u)*a - (1-v)*b) * h


open Equiv
lemma braid (B : ℚ → ℚ → ℚ) (c : ℚ)
    (h : ∀ x y, x ≠ y → B y x = c - B x y)
    (r : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      B x y * B y z = B x z * (B x y + B y z - c))
    (a b d : Fin n) (f : (Fin n → ℚ) → ℚ) (z : Fin n → ℚ)
    (hz : Function.Injective z) (ab : a ≠ b) (bd : b ≠ d) (ad : a ≠ d) :
    op B a b (op B b d (op B a b f)) z =
    op B b d (op B a b (op B b d f)) z := by
  have he : ((z ∘ swap b d) ∘ swap a b) ∘ swap b d =
      ((z ∘ swap a b) ∘ swap b d) ∘ swap a b := by
    funext i
    by_cases ha : i = a
    · simp [ha, swap_apply_of_ne_of_ne ab ad, swap_apply_of_ne_of_ne ad.symm bd.symm]
    by_cases hb : i = b
    · simp [hb, swap_apply_of_ne_of_ne ab ad, swap_apply_of_ne_of_ne ad.symm bd.symm]
    by_cases hd : i = d
    · simp [hd, swap_apply_of_ne_of_ne ab ad, swap_apply_of_ne_of_ne ad.symm bd.symm]
    simp [swap_apply_of_ne_of_ne ha hb, swap_apply_of_ne_of_ne hb hd]
  simp only [op, twice, he, Function.comp_apply, swap_apply_left, swap_apply_right,
    swap_apply_of_ne_of_ne ab ad, swap_apply_of_ne_of_ne ad.symm bd.symm,
    h _ _ (hz.ne ab), h _ _ (hz.ne bd)]
  exact alg _ _ _ _ _ _ _ _ _ _ (r _ _ _ (hz.ne ab) (hz.ne bd) (hz.ne ad))

lemma far (B : ℚ → ℚ → ℚ) (a b d e : Fin n) (f : (Fin n → ℚ) → ℚ) (z : Fin n → ℚ)
    (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e) :
    op B a b (op B d e f) z = op B d e (op B a b f) z := by
  have he : (z ∘ swap a b) ∘ swap d e = (z ∘ swap d e) ∘ swap a b := by
    funext i
    by_cases h : i = d
    · simp [h, swap_apply_of_ne_of_ne ad.symm bd.symm, swap_apply_of_ne_of_ne ae.symm be.symm]
    by_cases k : i = e
    · simp [k, swap_apply_of_ne_of_ne ad.symm bd.symm, swap_apply_of_ne_of_ne ae.symm be.symm]
    simp [swap_apply_of_ne_of_ne h k, swap_apply_of_ne_of_ne
      (show swap a b i ≠ d by rw [Ne, swap_apply_eq_iff, swap_apply_of_ne_of_ne ad.symm bd.symm]; exact h)
      (show swap a b i ≠ e by rw [Ne, swap_apply_eq_iff, swap_apply_of_ne_of_ne ae.symm be.symm]; exact k)]
  simp only [op, he, Function.comp_apply, swap_apply_of_ne_of_ne ad ae,
    swap_apply_of_ne_of_ne bd be, swap_apply_of_ne_of_ne ad.symm bd.symm,
    swap_apply_of_ne_of_ne ae.symm be.symm]
  ring


def T (t x y : ℚ) := -(1-t)*y/(x-y)
def P (x y : ℚ) := x/(x-y)

lemma ts (t x y : ℚ) (h : x ≠ y) : T t y x = 1-t - T t x y := by
  unfold T
  rw [← neg_sub x y]
  field_simp
  ring

lemma ps (x y : ℚ) (h : x ≠ y) : P y x = 1 - P x y := by
  unfold P
  rw [← neg_sub x y]
  field_simp
  ring

lemma tr (t x y z : ℚ) (h : x ≠ y) (k : y ≠ z) (m : x ≠ z) :
    T t x y * T t y z = T t x z * (T t x y + T t y z - (1-t)) := by
  unfold T
  field_simp
  ring

lemma pr (x y z : ℚ) (h : x ≠ y) (k : y ≠ z) (m : x ≠ z) :
    P x y * P y z = P x z * (P x y + P y z - 1) := by
  unfold P
  field_simp
  ring

def Same (f g : (Fin n → ℚ) → ℚ) := ∀ z, Function.Injective z → f z = g z

lemma reflS (f : (Fin n → ℚ) → ℚ) : Same f f := fun _ _ => rfl

lemma liftT (t : ℚ) (i : ℕ) (hi : i+1 < n) {f g : (Fin n → ℚ) → ℚ} (e : Same f g) :
    Same (demazureLusztig t i hi f)
      (op (T t) ⟨i,by omega⟩ ⟨i+1,hi⟩ g) := by
  intro z hz
  have hn := hz.ne (show (⟨i,by omega⟩ : Fin n) ≠ ⟨i+1,hi⟩ by simp)
  unfold demazureLusztig
  dsimp only
  rw [e z hz, e _ (hz.comp (adjSwap i hi).injective)]
  unfold op T adjSwap
  field_simp
  ring

lemma liftP (i : ℕ) (hi : i+1 < n) {f g : (Fin n → ℚ) → ℚ} (e : Same f g) :
    Same (demazureOp i hi f) (op P ⟨i,by omega⟩ ⟨i+1,hi⟩ g) := by
  intro z hz
  have hn := hz.ne (show (⟨i,by omega⟩ : Fin n) ≠ ⟨i+1,hi⟩ by simp)
  unfold demazureOp
  dsimp only
  rw [e z hz, e _ (hz.comp (adjSwap i hi).injective)]
  unfold op P adjSwap
  field_simp
  ring


end OMA.Aux_mo_380244

open OMA.Aux_mo_380244

theorem OMA.solution : type_of% @OMA.S_mo_380244.main := by
  constructor
  · intro n l z _ hn
    refine ⟨by simp [whittakerCS, csDeformedDenom], spec l z hn, ?_, limW l z⟩
    intro σ
    refine ⟨?_, symmM l z σ⟩
    rw [← spec l z hn, ← spec l (z ∘ σ) (fun i => hn (σ i)), symmM]
  intro n t f z hz
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have e := liftT t i hi (reflS f)
    rw [liftT t i hi e z hz, e z hz, quad _ _ (ts t) _ _ _ _ (hz.ne (by simp))]
    ring
  · intro i j hi hj hij
    rw [liftT t i hi (liftT t j hj (reflS f)) z hz,
      liftT t j hj (liftT t i hi (reflS f)) z hz]
    apply far <;> simp only [ne_eq, Fin.mk.injEq] <;> omega
  · intro i hi hj
    rw [liftT t i hi (liftT t (i+1) hj (liftT t i hi (reflS f))) z hz,
      liftT t (i+1) hj (liftT t i hi (liftT t (i+1) hj (reflS f))) z hz]
    apply braid _ _ (ts t) (tr t) _ _ _ _ _ hz <;> simp
    omega
  · intro i hi
    constructor
    · simp [demazureLusztig, demazureOp, adjSwap, twice]
    · have e := liftP i hi (reflS f)
      rw [liftP i hi e z hz, e z hz, quad _ _ ps _ _ _ _ (hz.ne (by simp))]
      ring
  · intro i hi hj
    rw [liftP i hi (liftP (i+1) hj (liftP i hi (reflS f))) z hz,
      liftP (i+1) hj (liftP i hi (liftP (i+1) hj (reflS f))) z hz]
    apply braid _ _ ps pr _ _ _ _ _ hz <;> simp
    omega
  · intro hs i hi
    rw [liftT t i hi (reflS f) z hz, liftP i hi (reflS f) z hz]
    simp only [op, hs]
    constructor <;> ring

