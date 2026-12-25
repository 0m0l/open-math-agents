import OMAStatements.S_mo_456658
import Mathlib
open OMA.S_mo_456658 Finset
namespace Fock
noncomputable section
abbrev S := Finset ℕ
abbrev M := ℕ →₀ ℕ
def up (d : ℕ) (s : S) := s.image (fun i => i + d + 1)
def push (d : ℕ) (s : S) := insert d (up d s)
def down (d : ℕ) (s : S) := (s.erase d).image (fun i => i - (d+1))
lemma above (d : ℕ) (s : S) : d ∉ up d s := by
  simp [up]; intros; omega
lemma restore (d : ℕ) (s : S) (h : ∀ i ∈ s, d ≤ i) :
    up d (down d s) = s.erase d := by
  unfold up down
  rw [image_image]
  apply image_congr (g := id) (by
    intro i hi
    have := h i (mem_of_mem_erase hi)
    have := mem_erase.mp hi
    simp only [Function.comp_apply, id_eq]
    omega) |>.trans
  simp
lemma undo (d : ℕ) (s : S) : down d (push d s) = s := by
  simp only [down, push, erase_insert (above d s)]
  simp [up, image_image, Function.comp_def,
    show ∀ i : ℕ, i + d + 1 - (d + 1) = i from by intros; omega]
lemma upsize (d : ℕ) (s : S) : (up d s).card = s.card :=
  card_image_of_injective _ (by intro i j h; dsimp at h; omega)
def wt (s : S) := ∑ i ∈ s, i
lemma upwt (d : ℕ) (s : S) : wt (up d s) = wt s + s.card * (d+1) := by
  unfold wt up
  rw [sum_image (by intro i _ j _ h; dsimp at h; omega)]
  simp [add_assoc, sum_add_distrib]
def move (p : S × S) : S × S :=
  (if 0 ∈ p.2 then up 0 p.1 else push 0 p.1, down 0 p.2)
def back (p : S × S) : S × S :=
  (down 0 p.1, if 0 ∈ p.1 then up 0 p.2 else push 0 p.2)
lemma du (s : S) : down 0 (up 0 s) = s := by
  simpa only [down, push, erase_insert (above 0 s), erase_eq_of_notMem (above 0 s)] using undo 0 s
lemma ud (s : S) : up 0 (down 0 s) = s.erase 0 := restore _ _ (by simp)
def shift : (S × S) ≃ (S × S) where
  toFun := move
  invFun := back
  left_inv := by
    rintro ⟨s,t⟩
    by_cases h : 0 ∈ t
    · simp [back, move, h, above, du, push, ud]
    · simp only [back, move, h, if_false, undo, ud, erase_eq_of_notMem h]
      simp [push]
  right_inv := by
    rintro ⟨s,t⟩
    by_cases h : 0 ∈ s
    · simp [back, move, h, above, du, push, ud]
    · simp only [back, move, h, if_false, undo, ud, erase_eq_of_notMem h]
      simp [push]
def condP (N : ℕ) (k D : ℤ) (p : S × S) : Prop :=
  (∀ i ∈ p.2, i < N) ∧ (p.1.card : ℤ) - p.2.card = k ∧
  2 * ((wt p.1 : ℤ) + wt p.2 + p.2.card) = D + k*(k-1)
lemma step (N : ℕ) (k D : ℤ) (p : S × S) :
    condP (N+1) k D p ↔ condP N (k+1) D (shift p) := by
  obtain ⟨s,t⟩ := p
  have B : (∀ i ∈ t, i < N+1) ↔ ∀ i ∈ down 0 t, i < N := by
    constructor
    · simp only [down, forall_mem_image, mem_erase]
      intro h i hi
      specialize h i hi.2
      omega
    · intro h i hi
      by_cases e : i = 0
      · omega
      have := h _ (mem_image_of_mem (fun j => j - (0+1 : ℕ)) (mem_erase.mpr ⟨e,hi⟩))
      omega
  have w := upwt 0 (down 0 t)
  have c := upsize 0 (down 0 t)
  rw [ud] at w c
  have wt0 : wt (t.erase 0) = wt t := by
    unfold wt
    apply sum_subset (erase_subset ..)
    simp_all only [mem_erase]; grind
  rw [wt0] at w
  have ps : wt (push 0 s) = wt s + s.card := by
    unfold push
    rw [wt, sum_insert (above 0 s), zero_add]
    simpa [wt] using upwt 0 s
  have pc : (push 0 s).card = s.card + 1 := by rw [push, card_insert_of_notMem (above 0 s), upsize]
  have r : D + (k+1)*(k+1-1) = D + k*(k-1) + 2*k := by ring
  by_cases h : 0 ∈ t
  · have := card_erase_add_one h
    simp only [condP, shift, Equiv.coe_fn_mk, move, h, if_true, upsize, upwt, B, r]
    apply and_congr_right; intro _
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> omega
  · rw [erase_eq_of_notMem h] at c
    simp only [condP, shift, Equiv.coe_fn_mk, move, h, if_false, pc, ps, B, r]
    apply and_congr_right; intro _
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> omega

def pack : ℕ → M → S
  | 0, _ => ∅
  | n+1, f => push (f n) (pack n f)
lemma size (n : ℕ) (f : M) : (pack n f).card = n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack, push, card_insert_of_notMem (above _ _), upsize, ih]
lemma energy (n : ℕ) (f : M) :
    2 * (wt (pack n f) : ℤ) = 2 * (∑ i ∈ range n, ((i+1)*f i : ℕ) : ℕ) + (n : ℤ)*(n-1) := by
  induction n with
  | zero => simp [wt, pack]
  | succ n ih =>
    rw [pack, push, wt, sum_insert (above _ _), sum_range_succ]
    change 2 * ((↑(f n + wt (up (f n) (pack n f))) : ℤ)) = _
    rw [upwt, size]
    push_cast at *
    linarith
lemma uniqueGap (n : ℕ) (f g : M) (h : pack n f = pack n g) :
    ∀ i < n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pack, pack] at h
    have le (d : ℕ) (s : S) : ∀ i ∈ push d s, d ≤ i := by
      simp [push, up]; intros; omega
    have e : f n = g n := le_antisymm
      (le _ (pack n f) _ (by rw [h]; exact mem_insert_self ..))
      (le _ (pack n g) _ (by rw [← h]; exact mem_insert_self ..))
    rw [e] at h
    have a := congrArg (down (g n)) h
    rw [undo, undo] at a
    intro i hi
    by_cases b : i = n
    · exact b ▸ e
    exact ih a i (by omega)
lemma realize (n : ℕ) (s : S) (h : s.card = n) :
    ∃ f : M, pack n f = s ∧ ∀ i ≥ n, f i = 0 := by
  induction n generalizing s with
  | zero => exact ⟨0, by simp [pack, card_eq_zero.mp h], by simp⟩
  | succ n ih =>
    let d := s.min' (card_pos.mp (by omega))
    have hd : d ∈ s := min'_mem .. 
    have e : push d (down d s) = s := by
      rw [push, restore _ _ (fun i hi => min'_le _ _ hi), insert_erase hd]
    have c := congrArg Finset.card e
    rw [push, card_insert_of_notMem (above _ _), upsize] at c
    obtain ⟨f,hf,hz⟩ := ih _ (by omega : (down d s).card = n)
    refine ⟨f + Finsupp.single n d, ?_, ?_⟩
    · have eq (m : ℕ) (hm : m ≤ n) : pack m (f + Finsupp.single n d) = pack m f := by
        induction m with
        | zero => rfl
        | succ m im =>
          rw [pack, pack, im (by omega), Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega : m ≠ n), add_zero]
      rw [pack, eq n le_rfl, hf, Finsupp.add_apply, hz n le_rfl, Finsupp.single_eq_same, zero_add, e]
    · intro i hi
      simp [hz i (by omega), show n ≠ i by omega]
def cost (f : M) := f.sum fun i a => (i+1)*a
lemma base (n : ℕ) (D : ℤ) (H : D ≤ 2*(n : ℤ)) :
    Nonempty ({p // condP 0 n D p} ≃ {f : M // 2*(cost f : ℤ) = D}) := by
  have bound (f : M) (hf : 2*(cost f : ℤ) = D) : ∀ i ≥ n, f i = 0 := by
    intro i hi
    by_contra hn
    have e : (i+1)*f i ≤ cost f :=
      single_le_sum (f := fun j => (j+1)*f j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hn)
    have := Nat.le_mul_of_pos_right (i+1) (Nat.pos_of_ne_zero hn)
    omega
  have en (f : M) (hz : ∀ i ≥ n, f i = 0) :
      2 * (wt (pack n f) : ℤ) = 2 * (cost f : ℤ) + (n : ℤ)*(n-1) := by
    have e : cost f = ∑ i ∈ range n, (i+1)*f i := by
      apply sum_subset (s₁ := f.support)
      · intro i hi
        rw [mem_range]
        exact lt_of_not_ge (fun h => Finsupp.mem_support_iff.mp hi (hz i h))
      · simp
    rw [e, energy]
  let T : {f : M // 2*(cost f : ℤ) = D} → {p // condP 0 n D p} :=
    fun f => ⟨(pack n f, ∅), by simp [condP, size, en f.val (bound _ f.property), f.property, show wt ∅ = 0 by simp [wt]]⟩
  refine ⟨(Equiv.ofBijective T ⟨?_, ?_⟩).symm⟩
  · intro f g h
    apply Subtype.ext
    ext i
    by_cases hi : i < n
    · exact uniqueGap n _ _ (congrArg (fun p => p.val.1) h) i hi
    · rw [bound _ f.property i (by omega), bound _ g.property i (by omega)]
  · rintro ⟨⟨s,t⟩,ht,hc,hw⟩
    have et : t = ∅ := by ext i; simp; exact fun hi => Nat.not_lt_zero i (ht i hi)
    subst t
    simp [show wt ∅ = 0 by simp [wt]] at hc hw
    obtain ⟨f,hf,hz⟩ := realize n s hc
    have := en f hz
    rw [hf] at this
    exact ⟨⟨f, by omega⟩, Subtype.ext (Prod.ext hf rfl)⟩
lemma reduce (N : ℕ) (k D : ℤ) (h : 0 ≤ k + N) (b : D ≤ 2*(k+N)) :
    Nonempty ({p // condP N k D p} ≃ {f : M // 2*(cost f : ℤ) = D}) := by
  induction N generalizing k with
  | zero =>
    simp at h b
    lift k to ℕ using h
    exact base _ _ b
  | succ N ih =>
    obtain ⟨e⟩ := ih (k+1) (by omega) (by omega)
    exact ⟨(shift.subtypeEquiv (step N k D)).trans e⟩
lemma correspondence (k : ℤ) (E : ℕ) :
    Nonempty
      ({p : S × S // (p.1.card : ℤ) - p.2.card = k ∧
        (∑ a ∈ p.1, a) + (∑ b ∈ p.2, (b + 1)) = E} ≃
       {f : M // (cost f : ℤ) + k*(k-1)/2 = E}) := by
  let N := E + k.natAbs + 1
  let D := 2*(E : ℤ) - k*(k-1)
  have nn : 0 ≤ k*(k-1) := by
    rcases le_or_gt k 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  obtain ⟨e⟩ := reduce N k D (by unfold N; omega) (by unfold N D; omega)
  refine ⟨(Equiv.subtypeEquiv (Equiv.refl _) ?_).trans (e.trans
    (Equiv.subtypeEquiv (Equiv.refl _) ?_))⟩
  · intro p
    change _ ↔ condP N k D p
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    change (_ ∧ wt p.1 + (wt p.2 + p.2.card) = E) ↔ _
    unfold condP D
    constructor
    · rintro ⟨a,b⟩
      refine ⟨?_, a, by omega⟩
      intro i hi
      have : i ≤ wt p.2 := single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
      unfold N; omega
    · omega
  · intro f
    change 2*(cost f : ℤ) = D ↔ (cost f : ℤ) + k*(k-1)/2 = E
    have ev : Even (k*(k-1)) := by simp [Int.even_mul]; exact Int.even_or_odd k
    obtain ⟨j,hj⟩ := ev
    unfold D
    omega
open MvPolynomial
abbrev P := MvPolynomial ℕ ℂ
lemma diag (i : ℕ) (p : P) (m : M) :
    coeff m (X i * pderiv i p) = (m i : ℂ) * coeff m p := by
  induction p using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial]
    split
    · subst n; simp
    · simp
  | add p q hp hq => simp [mul_add, hp, hq]
lemma dc (i : ℕ) (p : P) (m : M) :
    coeff m (pderiv i p) = ((m i : ℂ)+1) * coeff (Finsupp.single i 1 + m) p := by
  rw [← coeff_X_mul m i, diag]
  simp [add_comm]
lemma commute (i j : ℕ) (p : P) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  rw [dc, dc, dc, dc, add_left_comm (Finsupp.single j 1) (Finsupp.single i 1)]
  by_cases h : i = j
  · subst j; rfl
  simp [h, Ne.symm h, mul_left_comm]
lemma lower (i : ℕ) (p : P) (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have H (m : M) (hm : m ∈ (pderiv i p).support) :
      m.sum (fun _ a => a) + 1 ≤ p.totalDegree := by
    rw [MvPolynomial.mem_support_iff, dc] at hm
    have e := le_totalDegree (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm))
    rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp), add_comm] at e
    exact e
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
  have := H m hm
  have b : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le (fun n hn => Nat.le_sub_one_of_lt (H n hn))
  omega

lemma jzero (x : AlgFock) (k : ℤ) : opJ0 x k = (k : ℂ) • x k := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy,smul_add]
  | single i p =>
    by_cases h : i = k <;> simp [opJ0, h]
lemma minimal {A : Type} (Q : A → Prop) (d : A → ℕ) (h : ∃ a, Q a) :
    ∃ a, Q a ∧ ∀ b, Q b → d a ≤ d b := by
  classical
  have e : ∃ n, ∃ a, Q a ∧ d a = n := by obtain ⟨a,ha⟩ := h; exact ⟨_,a,ha,rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec e
  exact ⟨a,ha, fun b hb => he ▸ Nat.find_min' e ⟨b,hb,rfl⟩⟩

lemma irreducible (W : Submodule ℂ AlgFock) (hw : W ≠ ⊥)
    (j : ∀ x ∈ W, opJ0 x ∈ W)
    (neg : ∀ n : ℕ, ∀ x ∈ W, opJNeg n x ∈ W)
    (pos : ∀ n : ℕ, ∀ x ∈ W, opJPos n x ∈ W)
    (sh : ∀ w : ℤ, ∀ x ∈ W, opShift w x ∈ W) : W = ⊤ := by
  classical
  obtain ⟨x, ⟨hx,hne⟩, hmin⟩ := minimal (fun x => x ∈ W ∧ x ≠ 0)
    (fun x => x.support.card) (Submodule.exists_mem_ne_zero_of_ne_bot hw)
  obtain ⟨k,hk⟩ := Finsupp.support_nonempty_iff.mpr hne
  have ex : Finsupp.single k (x k) = x := by
    let y := opJ0 x - (k : ℂ) • x
    have eq (i : ℤ) : y i = ((i : ℂ) - k) • x i := by simp [y, jzero, sub_smul]
    have yz : y = 0 := by
      by_contra hn
      have sub : y.support ⊂ x.support := by
        refine ⟨?_, fun H => ?_⟩
        · intro i hi
          rw [Finsupp.mem_support_iff, eq] at hi
          exact Finsupp.mem_support_iff.mpr (fun e => hi (by rw [e, smul_zero]))
        · exact Finsupp.mem_support_iff.mp (H hk) (by simp [eq])
      exact (card_lt_card sub).not_ge (hmin y ⟨W.sub_mem (j _ hx) (W.smul_mem _ hx), hn⟩)
    ext i
    by_cases h : i = k
    · simp [h]
    have t := eq i
    rw [yz, Finsupp.zero_apply] at t
    have ne : (i : ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    rw [Finsupp.single_eq_of_ne h, (smul_eq_zero.mp t.symm).resolve_left ne]
  obtain ⟨p,⟨hp,hp0⟩,mp⟩ := minimal (fun p : P => Finsupp.single k p ∈ W ∧ p ≠ 0)
    totalDegree ⟨x k, ex.symm ▸ hx, Finsupp.mem_support_iff.mp hk⟩
  have dz (i : ℕ) : pderiv i p = 0 := by
    by_contra hn
    have h := pos i _ hp
    simp only [opJPos, Finsupp.lsum_single, LinearMap.comp_apply, Finsupp.lsingle_apply,
      LinearMap.smul_apply] at h
    have r := W.smul_mem (((i+1 : ℕ) : ℂ)⁻¹) h
    rw [Finsupp.smul_single, inv_smul_smul₀ (by exact_mod_cast Nat.succ_ne_zero i : ((i+1 : ℕ) : ℂ) ≠ 0)] at r
    exact (lower i p hn).not_ge (mp _ ⟨r, hn⟩)
  have cp : p = C (coeff 0 p) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hm
    have e := diag i p m
    rw [dz, mul_zero, coeff_zero] at e
    have ne : (m i : ℂ) ≠ 0 := by exact_mod_cast Finsupp.mem_support_iff.mp hi
    simp [coeff_C, Ne.symm hm, (mul_eq_zero.mp e.symm).resolve_left ne]
  have unit : Finsupp.single k (1 : P) ∈ W := by
    have nz : coeff 0 p ≠ 0 := fun h => hp0 (cp.trans (by rw [h,map_zero]))
    have r := W.smul_mem (coeff 0 p)⁻¹ hp
    rw [Finsupp.smul_single, MvPolynomial.smul_eq_C_mul, cp, coeff_C, if_pos rfl, ← map_mul, inv_mul_cancel₀ nz, map_one] at r
    exact r
  apply top_unique
  intro z hz
  clear hz
  induction z using Finsupp.induction_linear with
  | zero => exact W.zero_mem
  | add x y hx hy => exact W.add_mem hx hy
  | single l q =>
    induction q using MvPolynomial.induction_on with
    | C a =>
      have r := W.smul_mem a (sh (l-k) _ unit)
      simpa [opShift, Finsupp.smul_single, MvPolynomial.smul_eq_C_mul] using r
    | add a b ha hb => rw [Finsupp.single_add]; exact W.add_mem ha hb
    | mul_X a i ha => simpa [opJNeg, mul_comm] using neg i _ ha
lemma plusJ (n : ℕ) (k : ℤ) (p : P) :
    opJPos n (Finsupp.single k p) = Finsupp.single k (((n+1 : ℕ) : ℂ) • pderiv n p) := by
  rw [opJPos, Finsupp.lsum_single]; rfl
lemma minusJ (n : ℕ) (k : ℤ) (p : P) :
    opJNeg n (Finsupp.single k p) = Finsupp.single k (X n * p) := by
  rw [opJNeg, Finsupp.lsum_single]; rfl
lemma rel1 (m n : ℕ) :
    (opJPos m).comp (opJNeg n) - (opJNeg n).comp (opJPos m) =
      (if m = n then ((m + 1 : ℕ) : ℂ) else 0) • (LinearMap.id : AlgFock →ₗ[ℂ] AlgFock) := by
  apply Finsupp.lhom_ext
  intro k p
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, plusJ, minusJ, LinearMap.smul_apply,
    LinearMap.id_apply, Finsupp.smul_single, ← Finsupp.single_sub]
  rw [Derivation.leibniz, smul_add, mul_smul_comm]
  by_cases h : m = n
  · subst n; simp
  · simp [h, pderiv_X_of_ne (Ne.symm h)]
lemma rel2 (m n : ℕ) :
    (opJPos m).comp (opJPos n) = (opJPos n).comp (opJPos m) := by
  apply Finsupp.lhom_ext
  intro k p
  simp [opJPos, map_smul, commute m n, smul_comm ((m : ℂ) + 1) ((n : ℂ) + 1)]
lemma rel3 (m n : ℕ) :
    (opJNeg m).comp (opJNeg n) = (opJNeg n).comp (opJNeg m) := by
  apply Finsupp.lhom_ext
  intro k p
  simp only [LinearMap.comp_apply, minusJ, mul_left_comm]
lemma rel4 (w : ℤ) :
    opJ0.comp (opShift w) - (opShift w).comp opJ0 = (w : ℂ) • opShift w := by
  apply Finsupp.lhom_ext
  intro k p
  simp [opJ0, opShift, add_smul, Finsupp.smul_single, Finsupp.single_add]
lemma testMode (γ : ℤ →₀ ℂ) (i j : ℤ) :
    laurentMul γ (Finsupp.single i 1) (j+i) = γ j := by
  classical
  unfold laurentMul
  have e (m : ℤ) (a : ℂ) : (Finsupp.single i (1 : ℂ)).sum
      (fun k b => Finsupp.single (m+k) (a*b)) = Finsupp.single (m+i) a := by
    rw [Finsupp.sum_single_index (by simp), mul_one]
  simp only [e]
  simp only [Finsupp.sum, Finsupp.finsetSum_apply]
  rw [sum_eq_single j]
  · simp
  · intro b _ h
    simp [h]
  · simp
lemma constantLoop (γ : ℤ →₀ ℂ) :
      ((∀ v : ℤ →₀ ℂ, (∀ m < 0, v m = 0) → ∀ m < 0, laurentMul γ v m = 0) ∧
       (∀ v : ℤ →₀ ℂ, (∀ m ≥ 0, v m = 0) → ∀ m ≥ 0, laurentMul γ v m = 0)) ↔
      (∀ m : ℤ, m ≠ 0 → γ m = 0) := by
  constructor
  · intro h m hm
    rcases lt_or_gt_of_ne hm with a|a
    · rw [← testMode γ 0 m]
      exact h.1 _ (fun j hj => Finsupp.single_eq_of_ne (by omega)) _ (by omega)
    · rw [← testMode γ (-1) m]
      exact h.2 _ (fun j hj => Finsupp.single_eq_of_ne (by omega)) _ (by omega)
  · intro h
    have e : γ = Finsupp.single 0 (γ 0) := by
      ext m
      by_cases hm : m = 0
      · simp [hm]
      rw [h m hm, Finsupp.single_eq_of_ne hm]
    have z (v : ℤ →₀ ℂ) (m : ℤ) (hv : v m = 0) : laurentMul γ v m = 0 := by
      rw [e, laurentMul, Finsupp.sum_single_index (by simp)]
      simp only [Finsupp.sum, Finsupp.finsetSum_apply, zero_add]
      apply sum_eq_zero
      intro i hi
      exact Finsupp.single_eq_of_ne (by intro a; subst i; exact Finsupp.mem_support_iff.mp hi hv)
    exact ⟨fun v hv m hm => z v m (hv m hm), fun v hv m hm => z v m (hv m hm)⟩
abbrev V := ℕ →₀ ℂ
lemma left (a b c : V) : h1Inner (a+b) c = h1Inner a c + h1Inner b c := by
  unfold h1Inner
  rw [Finsupp.sum_add_index' (by simp) (by simp [mul_add, add_mul])]
lemma right (a b c : V) : h1Inner a (b+c) = h1Inner a b + h1Inner a c := by
  simp [h1Inner, Finsupp.sum, mul_add, sum_add_distrib]
lemma herm (a b : V) : star (h1Inner a b) = h1Inner b a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [h1Inner]
  | add x y hx hy => rw [left, right, star_add, hx, hy]
  | single i x =>
    induction b using Finsupp.induction_linear with
    | zero => simp [h1Inner]
    | add x y hx hy => rw [right, left, star_add, hx, hy]
    | single j y =>
      by_cases h : i = j
      · subst j
        simp [h1Inner, star_mul]; ring
      · simp [h1Inner, h, Ne.symm h]
lemma normC (g h : LU1) : ‖psCocycle g h‖ = 1 := by
  have e := congrArg Complex.re (herm h.2.2 g.2.2)
  rw [Complex.star_def, Complex.conj_re] at e
  simp [psCocycle, norm_zpow, Complex.norm_exp, e, Circle.norm_coe]
lemma normal (g : LU1) : psCocycle lu1One g = 1 ∧ psCocycle g lu1One = 1 := by
  simp [psCocycle, lu1One, h1Inner]
lemma coc (a b c : LU1) :
    psCocycle a b * psCocycle (lu1Mul a b) c =
      psCocycle a (lu1Mul b c) * psCocycle b c := by
  simp only [psCocycle, lu1Mul, left, right, Circle.coe_mul, mul_zpow,
    zpow_add₀ (Circle.coe_ne_zero a.1)]
  rw [mul_mul_mul_comm, ← Complex.exp_add, mul_mul_mul_comm
    ((a.1 : ℂ) ^ b.2.1 * (a.1 : ℂ) ^ c.2.1) (Complex.exp _), ← Complex.exp_add]
  congr 1
  · ring
  · congr 1; ring
lemma nontriv : ¬ ∃ b : LU1 → ℂ, (∀ g, b g ≠ 0) ∧
    ∀ g h, psCocycle g h * b (lu1Mul g h) = b g * b h := by
  rintro ⟨b,h,e⟩
  let g : LU1 := (-1,0,0)
  let t : LU1 := (1,1,0)
  have he : lu1Mul g t = lu1Mul t g := by simp [lu1Mul,g,t]
  have r := e g t
  rw [he, mul_comm (b g), ← e t g] at r
  have := mul_right_cancel₀ (h _) r
  norm_num [psCocycle, g, t] at this
abbrev Label := ℤ × V
def A (g : LU1) (p : Label) : ℂ :=
  (g.1 : ℂ)^p.1 * Complex.exp (-(1/2 : ℂ)*h1Inner g.2.2 g.2.2 - h1Inner g.2.2 p.2)
lemma act (g : LU1) (p : Label) (a : ℂ) :
    basicAction g (Finsupp.single p a) = Finsupp.single (p + g.2) (a * A g p) := by
  rw [basicAction, Finsupp.lsum_single]
  change a • (A g p • Finsupp.single (p + g.2) (1 : ℂ)) = _
  rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one]
lemma ident : basicAction lu1One = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro p a
  rw [act]
  rw [show lu1One.2 = (0 : Label) from rfl, add_zero]
  simp [A, lu1One, h1Inner]
lemma compose (g h : LU1) :
    (basicAction g).comp (basicAction h) = psCocycle g h • basicAction (lu1Mul g h) := by
  apply Finsupp.lhom_ext
  intro p a
  rw [LinearMap.comp_apply, act, act, LinearMap.smul_apply, act, Finsupp.smul_single, smul_eq_mul]
  have e : (lu1Mul g h).2 = h.2 + g.2 := by simp [lu1Mul, Prod.ext_iff, add_comm]
  rw [e, add_assoc]
  congr 1
  simp only [A, lu1Mul, psCocycle, Prod.fst_add, Prod.snd_add, Circle.coe_mul, mul_zpow,
    zpow_add₀ (Circle.coe_ne_zero g.1), left, right]
  have comb (a b c x y : ℂ) :
      a * (b * Complex.exp x) * (c * Complex.exp y) =
      a * b * c * Complex.exp (x+y) := by rw [Complex.exp_add]; ring
  have comb' (a b c x y : ℂ) :
      a * Complex.exp x * (b * (c * Complex.exp y)) =
      a * b * c * Complex.exp (x+y) := by rw [Complex.exp_add]; ring
  rw [comb a, comb']
  congr 1
  · ring
  · congr 1; ring
lemma vacuum (k : ℤ) (f : V) :
    ∃ c : ℂ, c ≠ 0 ∧ basicAction (1,k,f) (Finsupp.single (0,0) 1) =
      c • Finsupp.single (k,f) 1 := by
  refine ⟨A (1,k,f) (0,0), by simp [A, Complex.exp_ne_zero], ?_⟩
  rw [act, Finsupp.smul_single]
  simp
lemma bleft (x y z : CohFock) :
    bargmannForm (x+y) z = bargmannForm x z + bargmannForm y z := by
  unfold bargmannForm
  apply Finsupp.sum_add_index'
  · simp
  · intro p a b
    simp [Finsupp.sum, add_mul, ite_add_ite, ← sum_add_distrib]
lemma bright (x y z : CohFock) :
    bargmannForm x (y+z) = bargmannForm x y + bargmannForm x z := by
  unfold bargmannForm
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro p _
  apply Finsupp.sum_add_index'
  · simp
  · intro q a b
    simp [mul_add, add_mul, ite_add_ite]
lemma bs (p q : Label) (a b : ℂ) :
    bargmannForm (Finsupp.single p a) (Finsupp.single q b) =
      if p.1 = q.1 then star a * b * Complex.exp (h1Inner p.2 q.2) else 0 := by
  unfold bargmannForm
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
lemma phase (g : LU1) (k : ℤ) :
    star ((g.1 : ℂ)^k) * (g.1 : ℂ)^k = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_zpow, Circle.norm_coe]
  simp
lemma preserve (g : LU1) (x y : CohFock) :
    bargmannForm (basicAction g x) (basicAction g y) = bargmannForm x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [bargmannForm]
  | add x z hx hz => rw [map_add, bleft, bleft, hx, hz]
  | single p a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [bargmannForm]
    | add y z hy hz => rw [map_add, bright, bright, hy, hz]
    | single q b =>
      rw [act, act, bs, bs]
      simp only [Prod.fst_add, Prod.snd_add, add_left_inj]
      split
      · rename_i h
        have se (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) := by
          simp [Complex.exp_conj]
        simp only [A, h, star_mul, se, star_sub, star_neg, star_div₀, star_one,
          star_ofNat, herm, left, right]
        have eq (a b z u v w : ℂ) :
            Complex.exp u * star z * a * (b * (z * Complex.exp v)) * Complex.exp w =
            star z * z * a * b * Complex.exp (u+v+w) := by
          rw [Complex.exp_add, Complex.exp_add]; ring
        rw [eq, phase, one_mul]
        congr 2
        ring
      · rfl

end
end Fock

open Fock

theorem OMA.solution : type_of% @OMA.S_mo_456658.main :=
  ⟨⟨normC, normal, coc, nontriv⟩,
   ⟨ident, compose, preserve, vacuum⟩,
   ⟨rel1, rel2, rel3, rel4, irreducible⟩,
   correspondence, constantLoop⟩
