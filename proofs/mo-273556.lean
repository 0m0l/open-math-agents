import OMAStatements.S_mo_273556
import Mathlib

-- Problem: mo-273556
-- Upstream: https://mathoverflow.net/questions/273556
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_273556
open OMA.S_mo_273556 Finset
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable (E : Module.End K M) (h : ∀ x, ∃ n : ℕ, (E ^ n) x = 0)
include h in
lemma trunc (u : K) (x : M) (n : ℕ) (hn : (E ^ n) x = 0) :
    expLN E h u x = expTrunc E n u x := by
  have stable (i j : ℕ) (hi : (E ^ i) x = 0) (hij : i ≤ j) :
      expTrunc E i u x = expTrunc E j u x := by
    apply sum_subset (range_mono hij)
    intro k _ hk
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt (mt mem_range.mpr hk))
    rw [add_comm, pow_add E, Module.End.mul_apply, hi, map_zero, smul_zero]
  unfold expLN
  rcases le_total (Classical.choose (h x)) n with a|a
  · exact stable _ _ (Classical.choose_spec (h x)) a
  · exact (stable _ _ hn a).symm

lemma vanish {i j : ℕ} {x : M} (hi : (E ^ i) x = 0) (hij : i ≤ j) :
    (E ^ j) x = 0 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, pow_add, Module.End.mul_apply, hi, map_zero]

lemma triangle (f : ℕ → ℕ → M) (n : ℕ) :
    (∑ k ∈ range n, ∑ i ∈ range (k+1), f i (k-i)) =
      ∑ i ∈ range n, ∑ j ∈ range (n-i), f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => f i (n-i)), sum_range_succ
      (fun i => ∑ j ∈ range (n+1-i), f i j), ← add_assoc, ← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      rw [show n+1-i = n-i+1 by have := mem_range.mp hi; omega, sum_range_succ]
    · simp

lemma rect (f : ℕ → ℕ → M) (a b : ℕ)
    (hf : ∀ i j, a ≤ i ∨ b ≤ j → f i j = 0) :
    (∑ k ∈ range (a+b), ∑ i ∈ range (k+1), f i (k-i)) =
      ∑ i ∈ range a, ∑ j ∈ range b, f i j := by
  rw [triangle]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.le_add_right a b)) ?_)
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    apply sum_subset (range_mono (by omega))
    exact fun j _ hj => hf i j (.inr (le_of_not_gt (mt mem_range.mpr hj)))
  · intro i _ hi
    exact sum_eq_zero fun j _ => hf i j (.inl (le_of_not_gt (mt mem_range.mpr hi)))

lemma binom (X : Module.End K M) (x : M) (n : ℕ) :
    (E^n) (X x) = ∑ i ∈ range (n+1), (n.choose i : K) • adPow E i X ((E^(n-i)) x) := by
  let L : Module.End K (Module.End K M) := LinearMap.mulLeft K E
  let R : Module.End K (Module.End K M) := LinearMap.mulRight K E
  have comm : Commute (L-R) R := by
    show (L-R)*R = R*(L-R)
    rw [sub_mul, mul_sub]
    congr 1
  have l (k : ℕ) : (L^k) X = E^k * X := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_assoc]
      rfl
  have r (k : ℕ) (Y : Module.End K M) : (R^k) Y = Y * E^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ, ← mul_assoc]
      rfl
  have a (k : ℕ) : ((L-R)^k) X = adPow E k X := by
    induction k with
    | zero => simp [adPow]
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; rfl
  have eq := comm.add_pow n
  rw [sub_add_cancel] at eq
  rw [← Module.End.mul_apply, ← l, eq, LinearMap.sum_apply, LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [← nsmul_eq_mul', (comm.pow_pow i (n-i)).eq, LinearMap.smul_apply,
    Module.End.mul_apply, a, r, LinearMap.smul_apply, Module.End.mul_apply, Nat.cast_smul_eq_nsmul]

include h in
lemma ez (x : M) : expLN E h 0 x = x := by
  obtain ⟨n,hn⟩ := h x
  rw [trunc E h _ _ (n+1) (vanish E hn (by omega)), expTrunc, sum_range_succ']
  simp

include h in
lemma ea (u : K) (x y : M) : expLN E h u (x+y) = expLN E h u x + expLN E h u y := by
  obtain ⟨a,ha⟩ := h x
  obtain ⟨b,hb⟩ := h y
  have hx := vanish E ha (Nat.le_add_right a b)
  have hy := vanish E hb (Nat.le_add_left b a)
  rw [trunc E h _ x _ hx, trunc E h _ y _ hy, trunc E h _ _ (a+b) (by rw [map_add,hx,hy,zero_add])]
  simp [expTrunc, smul_add, sum_add_distrib]

include h in
lemma es (u c : K) (x : M) : expLN E h u (c • x) = c • expLN E h u x := by
  obtain ⟨a,ha⟩ := h x
  rw [trunc E h _ x _ ha, trunc E h _ _ a (by rw [map_smul,ha,smul_zero])]
  simp only [expTrunc, map_smul, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

section
variable [CharZero K]
include h in
lemma plus (u v : K) (x : M) : expLN E h (u+v) x = expLN E h u (expLN E h v x) := by
  obtain ⟨n,hn⟩ := h x
  have kill (i j : ℕ) (hij : n ≤ i+j) : (E^i) ((E^j) x) = 0 := by
    rw [← Module.End.mul_apply, ← pow_add]
    exact vanish E hn hij
  rw [trunc E h v x n hn, trunc E h u _ n (by
    simp only [expTrunc, map_sum, map_smul]
    exact sum_eq_zero fun j _ => by rw [kill n j (by omega), smul_zero]),
    trunc E h _ x (n+n) (vanish E hn (by omega))]
  simp only [expTrunc, map_sum, map_smul, Finset.smul_sum]
  rw [← rect (fun i j => (u^i / (i.factorial : K)) •
    (v^j / (j.factorial : K)) • (E^i) ((E^j) x)) n n (by
      intro i j hij
      rw [kill i j (by omega), smul_zero, smul_zero])]
  apply sum_congr rfl
  intro k _
  rw [add_pow, sum_div, sum_smul]
  apply sum_congr rfl
  intro i hi
  have hik := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [smul_smul, ← Module.End.mul_apply, ← pow_add, Nat.add_sub_of_le hik, Nat.cast_choose K hik]
  congr 1
  have hk : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

include h in
lemma moveX (X : Module.End K M) (d : ℕ) (hd : adPow E d X = 0) (u : K) (x : M) :
    expLN E h u (X x) = ∑ i ∈ range d, (u^i / (i.factorial : K)) •
      adPow E i X (expLN E h u x) := by
  obtain ⟨n,hn⟩ := h x
  have kill (i j : ℕ) (hij : d ≤ i ∨ n ≤ j) : adPow E i X ((E^j) x) = 0 := by
    rcases hij with hi|hj
    · have ha : adPow E i X = 0 := by
        induction i, hi using Nat.le_induction with
        | base => exact hd
        | succ i _ ih => simp [adPow, ih]
      rw [ha, LinearMap.zero_apply]
    · rw [vanish E hn hj, map_zero]
  rw [trunc E h u x n hn, trunc E h u (X x) (d+n) (by
    rw [binom]
    exact sum_eq_zero fun i _ => by rw [kill i _ (by omega), smul_zero])]
  simp only [expTrunc, map_sum, map_smul, Finset.smul_sum]
  rw [← rect (fun i j => (u^i / (i.factorial : K)) •
    (u^j / (j.factorial : K)) • adPow E i X ((E^j) x)) d n (by
      intro i j hij
      rw [kill i j hij, smul_zero, smul_zero])]
  apply sum_congr rfl
  intro k _
  rw [binom, Finset.smul_sum]
  apply sum_congr rfl
  intro i hi
  have hik := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [smul_smul, smul_smul, Nat.cast_choose K hik]
  congr 1
  have hk : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hu : u^i * u^(k-i) = u^k := by rw [← pow_add, Nat.add_sub_of_le hik]
  field_simp
  all_goals rw [hu]

include h in
lemma conjX (X : Module.End K M) (d : ℕ) (hd : adPow E d X = 0) (u : K) (x : M) :
    expLN E h u (X (expLN E h (-u) x)) =
      ∑ i ∈ range d, (u^i / (i.factorial : K)) • adPow E i X x := by
  rw [moveX E h X d hd, ← plus, add_neg_cancel, ez]

variable (T : Kˣ →* (M ≃ₗ[K] M))
  (ht : ∀ (t : Kˣ) (x : M), T t (E x) = (t : K) • E (T t x))
include h ht in
lemma scale (t : Kˣ) (u : K) (x : M) :
    T t (expLN E h u x) = expLN E h (t.val*u) (T t x) := by
  have p (n : ℕ) : T t ((E^n) x) = t.val^n • (E^n) (T t x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' E, Module.End.mul_apply, ht, ih, map_smul, smul_smul, pow_succ',
        Module.End.mul_apply]
  obtain ⟨n,hn⟩ := h x
  have q := p n
  rw [hn, map_zero] at q
  rw [trunc E h _ x n hn, trunc E h _ _ n ((smul_eq_zero.mp q.symm).resolve_left
    (pow_ne_zero _ t.ne_zero))]
  simp only [expTrunc, map_sum, map_smul, p, smul_smul, mul_pow]
  apply sum_congr rfl
  intro i _
  congr 1
  ring

include h ht in
lemma product (b c : Kˣ × K) (x : M) :
    borelAct E h T (borelMul b c) x = borelAct E h T b (borelAct E h T c x) := by
  simp only [borelAct, borelMul, map_mul, LinearEquiv.mul_apply, scale E h T ht, plus E h]

include h ht in
lemma adj (X : Module.End K M) (r : ℤ) (d : ℕ)
    (w : ∀ (t : Kˣ) (x : M), T t (X x) = t.val^r • X (T t x))
    (hd : adPow E d X = 0) (b : Kˣ × K) (x : M) :
    borelAct E h T b (X (borelAct E h T (borelInv b) x)) =
      b.1.val^r • ∑ j ∈ range d, (b.2^j / (j.factorial : K)) • adPow E j X x := by
  have inv : T b.1 (T b.1⁻¹ x) = x := by
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  simp only [borelAct, borelInv, w, scale E h T ht, inv]
  rw [← mul_assoc, mul_neg, Units.mul_inv, neg_one_mul, es, conjX E h X d hd]

end
open Finsupp
variable (m : ℤ)
noncomputable def diag (t : Kˣ) : Module.End K (ℕ →₀ K) :=
  Finsupp.linearCombination K fun n : ℕ => single n (t.val^(m-(n : ℤ)))

lemma ds (t : Kˣ) (n : ℕ) (c : K) :
    diag m t (single n c) = single n (t.val^(m-(n : ℤ)) * c) := by
  rw [diag, linearCombination_single, smul_single, smul_eq_mul, mul_comm]

lemma dm (s t : Kˣ) (x : ℕ →₀ K) : diag m (s*t) x = diag m s (diag m t x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | single n c => rw [ds, ds, ds, Units.val_mul, mul_zpow, mul_assoc]

lemma doOne (x : ℕ →₀ K) : diag m 1 x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | single n c => simp [ds]

noncomputable def tor : Kˣ →* ((ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) where
  toFun t := { diag m t with
    invFun := diag m t⁻¹
    left_inv := fun x => by change diag m t⁻¹ (diag m t x) = x; rw [← dm, inv_mul_cancel, doOne]
    right_inv := fun x => by change diag m t (diag m t⁻¹ x) = x; rw [← dm, mul_inv_cancel, doOne] }
  map_one' := LinearEquiv.ext (doOne m)
  map_mul' s t := LinearEquiv.ext (dm m s t)

lemma ts (t : Kˣ) (n : ℕ) (c : K) :
    tor m t (single n c) = single n (t.val^(m-(n : ℤ)) * c) := ds m t n c

lemma hs (n : ℕ) (c : K) :
    vermaH m (single n c) = single n ((2*(m:K)-2*n)*c) := by
  simp [vermaH]

lemma fs (n : ℕ) (c : K) : vermaF (single n c) = single (n+1) c := by
  simp [vermaF]

lemma e0 (c : K) : vermaE m (single 0 c) = 0 := by
  simp [vermaE]

lemma en (n : ℕ) (c : K) :
    vermaE m (single (n+1) c) = single n (((n:K)+1)*(2*(m:K)-n)*c) := by
  simp [vermaE]

lemma nil (x : ℕ →₀ K) : ∃ n : ℕ, (vermaE m ^ n) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y a b =>
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    exact ⟨i+j, by rw [map_add, vanish _ hi (Nat.le_add_right i j),
      vanish _ hj (Nat.le_add_left j i), zero_add]⟩
  | single n c =>
    use n+1
    induction n generalizing c with
    | zero => simp [e0]
    | succ n ih => rw [pow_succ, Module.End.mul_apply, en, ih]

lemma singles {A B : Module.End K (ℕ →₀ K)}
    (p : ∀ n c, A (single n c) = B (single n c)) : A = B := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add,a,b]
  | single n c => exact p n c

lemma he : vermaH (K := K) m * vermaE m - vermaE m * vermaH m = (2 : K) • vermaE m := by
  apply singles
  intro n c
  cases n <;>
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hs, en, e0, map_zero, smul_zero, sub_zero, smul_single, smul_eq_mul, ← single_sub, Nat.cast_succ, Nat.cast_zero]
  congr 1
  ring

lemma hf : vermaH (K := K) m * vermaF - vermaF * vermaH m = (-2 : K) • vermaF := by
  apply singles
  intro n c
  cases n <;>
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, hs, fs, smul_single, smul_eq_mul, ← single_sub, Nat.cast_succ, Nat.cast_zero] <;>
    congr 1 <;> ring

lemma ef : vermaE (K := K) m * vermaF - vermaF * vermaE m = vermaH m := by
  apply singles
  intro n c
  cases n <;>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hs, fs, en, e0, map_zero, sub_zero, ← single_sub, Nat.cast_succ, Nat.cast_zero] <;>
    congr 1 <;> ring

lemma cas : vermaH (K := K) m * vermaH m + (2 : K) • vermaH m + (4 : K) • (vermaF * vermaE m) =
    (((4 * m * (m + 1) : ℤ) : K)) • (1 : Module.End K (ℕ →₀ K)) := by
  apply singles
  intro n c
  cases n <;>
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, hs, fs, en, e0, map_zero, smul_zero, add_zero, smul_single, smul_eq_mul, ← single_add, Nat.cast_succ, Nat.cast_zero, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one] <;>
    congr 1 <;> ring

lemma te (t : Kˣ) (x : ℕ →₀ K) :
    tor m t (vermaE m x) = t.val • vermaE m (tor m t x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b, smul_add]
  | single n c =>
    cases n with
    | zero => simp only [ts,e0,map_zero,smul_zero]
    | succ n =>
      rw [en, ts, ts, en, smul_single, smul_eq_mul,
        show m-(n:ℤ) = 1 + (m-((n+1:ℕ):ℤ)) by omega, zpow_add₀ t.ne_zero, zpow_one]
      congr 1
      ring

lemma th (t : Kˣ) (x : ℕ →₀ K) :
    tor m t (vermaH m x) = t.val^(0:ℤ) • vermaH m (tor m t x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b, smul_add]
  | single n c =>
    rw [hs, ts, ts, hs, zpow_zero, one_smul, mul_left_comm]

lemma tf (t : Kˣ) (x : ℕ →₀ K) :
    tor m t (vermaF x) = t.val^(-1:ℤ) • vermaF (tor m t x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b, smul_add]
  | single n c =>
    rw [fs, ts, ts, fs, smul_single, smul_eq_mul,
      show m-((n+1:ℕ):ℤ) = -1 + (m-(n:ℤ)) by omega, zpow_add₀ t.ne_zero, mul_assoc]

lemma ah : adPow (vermaE (K := K) m) 1 (vermaH m) = (-2 : K) • vermaE m := by
  have q := he (K := K) m
  rw [adPow, adPow]
  apply LinearMap.ext
  intro x
  have w := LinearMap.congr_fun q x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply] at w ⊢
  rw [neg_smul, ← w, neg_sub]

lemma ah2 : adPow (vermaE (K := K) m) 2 (vermaH m) = 0 := by
  rw [adPow, ah, mul_smul_comm, smul_mul_assoc]
  apply LinearMap.ext; intro x; simp only [LinearMap.sub_apply, sub_self, LinearMap.zero_apply]

lemma af : adPow (vermaE (K := K) m) 1 vermaF = vermaH m := ef m

lemma af2 : adPow (vermaE (K := K) m) 2 vermaF = (-2 : K) • vermaE m := by
  rw [adPow, af]
  exact ah m

lemma af3 : adPow (vermaE (K := K) m) 3 vermaF = 0 := by
  rw [adPow, af2, mul_smul_comm, smul_mul_assoc]
  apply LinearMap.ext; intro x; simp only [LinearMap.sub_apply, sub_self, LinearMap.zero_apply]

lemma zeroOps (x : ℕ →₀ K) :
    vermaE 0 x 0 = 0 ∧ vermaH 0 x 0 = 0 ∧ vermaF x 0 = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
  | single n c =>
    cases n with
    | zero => simp [e0,hs,fs]
    | succ n => cases n <;> simp [en,hs,fs]

lemma zeroTor (t : Kˣ) (x : ℕ →₀ K) : tor 0 t x 0 = x 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simp [a,b]
  | single n c => cases n <;> simp [ts]

lemma zeroB (b : Kˣ × K) (x : ℕ →₀ K) :
    borelAct (vermaE 0) (nil 0) (tor 0) b x 0 = x 0 := by
  obtain ⟨n,hn⟩ := nil 0 (tor 0 b.1 x)
  rw [borelAct, trunc _ _ _ _ (n+1) (vanish _ hn (by omega)), expTrunc, sum_range_succ']
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_smul, Module.End.one_apply, zeroTor]
  rw [sum_eq_zero, zero_add]
  intro i _
  rw [pow_succ' (vermaE 0), Module.End.mul_apply, (zeroOps _).1, smul_zero]

end OMA.Aux_mo_273556

open OMA.S_mo_273556 OMA.Aux_mo_273556 in
theorem OMA.solution : type_of% @OMA.S_mo_273556.main := by
  intro K _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M _ _ E h
    exact ⟨ez E h, plus E h, ea E h, es E h, conjX E h⟩
  · intro M _ _ E h T ht
    refine ⟨?_, product E h T ht, ?_⟩
    · intro x
      simp [borelAct, ez]
    · intro X r d w hd
      apply adj E h T ht X r d _ hd
      intro t x
      simpa only [LinearEquiv.symm_apply_apply] using w t (T t x)
  · intro m
    refine ⟨he m, hf m, ef m, cas m, nil m, tor m, ?_, ?_, ?_, ?_⟩
    · intro t n
      rw [ts, mul_one]
    · intro b x
      have q := adj _ (nil m) _ (te m) (vermaE m) 1 1
        (by simpa only [zpow_one] using (te (K := K) m))
        (by rw [adPow, adPow]; apply LinearMap.ext; intro y; simp only [LinearMap.sub_apply, sub_self, LinearMap.zero_apply]) b x
      simpa [adPow] using q
    · intro b x
      rw [adj _ (nil m) _ (te m) _ 0 2 (th m) (ah2 m)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ah,
        show adPow (vermaE (K := K) m) 0 (vermaH m) = vermaH m from rfl,
        LinearMap.smul_apply, zpow_zero, one_smul, pow_zero, pow_one, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, div_one]
      module
    · intro b x
      rw [adj _ (nil m) _ (te m) _ (-1) 3 (tf m) (af3 m)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, af2, af,
        show adPow (vermaE (K := K) m) 0 vermaF = vermaF from rfl,
        LinearMap.smul_apply, zpow_neg_one, Units.val_inv_eq_inv_val,
        one_smul, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one]
      congr 1
      module
  · refine ⟨nil 0, tor 0, ?_, ?_, ?_⟩
    · intro t n
      rw [ts, mul_one, zero_sub]
    · intro x hx
      exact ⟨(zeroOps x).1, (zeroOps x).2.1, (zeroOps x).2.2, fun b => (zeroB b x).trans hx⟩
    · intro b x
      exact ⟨(zeroOps x).1, (zeroOps x).2.1, (zeroOps x).2.2, zeroB b x⟩
