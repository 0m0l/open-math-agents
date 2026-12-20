import OMAStatements.S_mo_239152

/-!
# Distinct binary permanents have growth n^((1-o(1)) n)

The two blocks and the method of encoding digits in permanents are due to
hkvst, open-math-agents PR #110192. We reuse the prefix extension equivalence,
the interval and permanent lemmas, and adapt the final injection. We count
partial placements by a two-state recurrence, allowing the number of digits
to grow independently of the radix.

Source: https://mathoverflow.net/questions/239152
-/

open Finset
namespace PermanentDigits

variable {α : Type*} [Fintype α] [DecidableEq α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L18-L19 (via LTS Wiki)
private abbrev Assignment (A : ℕ → Finset α) (p : ℕ) :=
  {f : Fin p ↪ α // ∀ i, f i ∈ A i.val}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L21-L22 (via LTS Wiki)
private def available {A : ℕ → Finset α} {p : ℕ} (f : Assignment A p) :=
  A p \ univ.map f.val

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L24-L59 (via LTS Wiki)
private def grow (A : ℕ → Finset α) (p : ℕ) :
    Assignment A (p+1) ≃ ((f : Assignment A p) × ↥(available f)) where
  toFun g := by
    let f : Assignment A p := ⟨Fin.Embedding.init g.val, fun i => g.property i.castSucc⟩
    refine ⟨f, ⟨g.val (Fin.last p),mem_sdiff.mpr ⟨g.property _,?_⟩⟩⟩
    intro h
    obtain ⟨i,_,hi⟩ := mem_map.mp h
    exact Fin.castSucc_ne_last i (g.val.injective hi)
  invFun z := by
    have h := mem_sdiff.mp z.2.property
    have hnot : z.2.val ∉ Set.range z.1.val := by
      rintro ⟨i,hi⟩
      exact h.2 (mem_map.mpr ⟨i,mem_univ _,hi⟩)
    refine ⟨Fin.Embedding.snoc z.1.val hnot,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h.1
    · simpa using z.1.property j
  left_inv g := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.Embedding.coe_snoc]
    · simp [Fin.Embedding.coe_snoc]; rfl
  right_inv z := by
    rcases z with ⟨⟨f,hf⟩,⟨x,hx⟩⟩
    have hz : x ∉ Set.range f := by
      rintro ⟨j,rfl⟩
      exact (mem_sdiff.mp hx).2 (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
    apply Sigma.ext
    · exact Subtype.ext (Fin.Embedding.init_snoc f hz)
    · apply (Subtype.heq_iff_coe_eq (fun a => ?_)).mpr
      · exact Fin.Embedding.snoc_last (ha := hz)
      · change a ∈ A p \ univ.map (Fin.Embedding.init (Fin.Embedding.snoc f hz)) ↔ a ∈ A p \ univ.map f
        rw [Fin.Embedding.init_snoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L410-L431 (via LTS Wiki)
private lemma permanent_count (n : ℕ) (A : ℕ → Finset (Fin n)) :
    (Matrix.of (fun x j : Fin n => if x ∈ A j.val then (1:ℕ) else 0)).permanent =
      Fintype.card (Assignment A n) := by
  classical
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter (fun p => ∀ i, p i ∈ A i.val)
  have hprod (p : Equiv.Perm (Fin n)) :
      (∏ j : Fin n, (if p j ∈ A j.val then (1:ℕ) else 0)) = if (∀ i, p i ∈ A i.val) then 1 else 0 := by
    by_cases h : ∀ i, p i ∈ A i.val
    · simp [h]
    · rw [if_neg h]
      obtain ⟨j,hj⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  have hper : (Matrix.of (fun x j : Fin n => if x ∈ A j.val then (1:ℕ) else 0)).permanent =
      T.card := by simp only [Matrix.permanent,Matrix.of_apply,hprod,T,card_filter]
  let e : T ≃ Assignment A n := {
    toFun := fun p => ⟨p.val.toEmbedding,(mem_filter.mp p.property).2⟩
    invFun := fun f => ⟨Equiv.ofBijective f.val
      ((Fintype.bijective_iff_injective_and_card f.val).mpr ⟨f.val.injective,rfl⟩),
      mem_filter.mpr ⟨mem_univ _,f.property⟩⟩
    left_inv := fun p => Subtype.ext (Equiv.ext (fun _ => rfl))
    right_inv := fun f => Subtype.ext (Function.Embedding.ext (fun _ => rfl)) }
  exact hper.trans (by simpa only [Fintype.card_coe] using Fintype.card_congr e)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L121-L121 (via LTS Wiki)
private def window (n lo hi : ℕ) : Finset (Fin n) := univ.filter (fun j => lo ≤ j.val ∧ j.val < hi)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L123-L124 (via LTS Wiki)
private lemma in_window {n lo hi : ℕ} (j : Fin n) :
    j ∈ window n lo hi ↔ lo ≤ j.val ∧ j.val < hi := by simp [window]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L126-L137 (via LTS Wiki)
private lemma card_window {n lo hi : ℕ} (hh : hi ≤ n) :
    (window n lo hi).card = hi-lo := by
  have h : (window n lo hi).map Fin.valEmbedding = Ico lo hi := by
    ext j
    constructor
    · intro hj
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
      exact mem_Ico.mpr ((in_window x).mp hx)
    · intro hj
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      exact mem_map.mpr ⟨⟨j,by omega⟩,(in_window _).mpr ⟨hl,hu⟩,rfl⟩
  simpa using congrArg Finset.card h

section
variable {A : ℕ → Finset α} {p : ℕ}

private def hits (R : Finset α) (f : Assignment A p) :=
  (univ.map f.val ∩ R).card

private noncomputable def ways (A : ℕ → Finset α) (R : Finset α) (p k : ℕ) :=
  ∑ f : Assignment A p, if hits R f = k then 1 else (0 : ℕ)

omit [Fintype α] in
private lemma hit_next (R : Finset α) (f : Assignment A p) (x : ↥(available f)) :
    hits R ((grow A p).symm ⟨f,x⟩) =
      if x.val ∈ R then hits R f + 1 else hits R f := by
  have h : univ.map ((grow A p).symm ⟨f,x⟩).val = insert x.val (univ.map f.val) := by
    ext a
    simp only [mem_map,mem_univ,true_and,mem_insert]
    rw [Fin.exists_fin_succ']
    simp [grow, Fin.Embedding.coe_snoc, or_comm, eq_comm]
  unfold hits
  rw [h]
  split
  · rename_i hx
    rw [insert_inter_of_mem hx,card_insert_of_notMem]
    exact fun h => (mem_sdiff.mp x.property).2 (mem_inter.mp h).1
  · exact congrArg card (insert_inter_of_notMem (by assumption))

/-- The number of ways with k hits follows a two-term recurrence.
The only states needed when R is partly available are k=0,1. -/
private lemma step (R : Finset α) (k : ℕ)
    (hl : A p ⊆ R ∨ ∀ i < p, A i \ R ⊆ A p)
    (hr : k ≤ 1 ∨ R ⊆ A p) :
    ways A R (p+1) k = ways A R p k * ((A p \ R).card + k - p) +
      ways A R p (k-1) * (if k = 0 then 0 else (A p ∩ R).card + 1 - k) := by
  classical
  unfold ways
  rw [← Equiv.sum_comp (grow A p).symm,Fintype.sum_sigma, sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  simp only [hit_next]
  rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach (available f) (fun x =>
    if (if x ∈ R then hits R f + 1 else hits R f) = k then 1 else (0:ℕ))]
  have hi (x : α) : (if (if x ∈ R then hits R f + 1 else hits R f) = k then 1 else (0:ℕ)) =
      if x ∈ R then (if hits R f + 1 = k then 1 else 0) else (if hits R f = k then 1 else 0) := by
    split_ifs <;> rfl
  simp_rw [hi]
  rw [sum_ite,filter_mem_eq_inter,← sdiff_eq_filter]
  simp only [sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [add_comm]
  have hs := card_inter_add_card_sdiff (univ.map f.val) R
  rw [card_map,card_univ,Fintype.card_fin] at hs
  change hits R f + _ = p at hs
  congr 1
  · split
    · rename_i h
      have hEq : available f \ R = (A p \ R) \ (univ.map f.val \ R) := by
        ext x; simp only [available,mem_sdiff]; by_cases h : x ∈ R <;> simp [h]
      rw [hEq]
      rcases hl with hl | hl
      · rw [sdiff_eq_empty_iff_subset.mpr hl]
        simp; omega
      · rw [card_sdiff_of_subset]
        · omega
        · intro x hx
          obtain ⟨hx,hR⟩ := mem_sdiff.mp hx
          obtain ⟨i,_,rfl⟩ := mem_map.mp hx
          exact mem_sdiff.mpr ⟨hl _ i.isLt (mem_sdiff.mpr ⟨f.property i,hR⟩),hR⟩
    · rfl
  · by_cases hk : k = 0
    · simp [hk]
    simp only [if_neg hk, show (hits R f = k-1) = (hits R f + 1 = k) by apply propext; omega]
    split
    · have hEq : available f ∩ R = (A p ∩ R) \ (univ.map f.val ∩ R) := by
        ext x; simp only [available,mem_sdiff,mem_inter]; by_cases h : x ∈ R <;> simp [h]
      rw [hEq,card_sdiff_of_subset]
      · change _ - hits R f = _; omega
      · rcases hr with h | h
        · have hz : hits R f = 0 := by omega
          unfold hits at hz
          rw [card_eq_zero.mp hz]
          exact empty_subset _
        · exact fun x hx => mem_inter.mpr ⟨h (mem_inter.mp hx).2,(mem_inter.mp hx).2⟩
    · rfl

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L144-L146 (via LTS Wiki)
private def board (n d m : ℕ) (b : ℕ → ℕ) (p : ℕ) :=
  if p ≤ m+d then
    window n 0 (min (d+p) (m+d)) ∪ window n (m+d) (m+d+b p)
  else window n (m+d) n

private noncomputable abbrev W (n d m : ℕ) (b : ℕ → ℕ) :=
  ways (board n d m b) (window n (m+d) n)

section
variable {n d m p k : ℕ} {b : ℕ → ℕ}

private lemma early (hn : n = m+d+d) (hb : ∀ i, b i ≤ d)
    (hp : p ≤ m+d) (hk : k ≤ 1) :
    W n d m b (p+1) k = W n d m b p k * (min (d+p) (m+d) + k - p) +
      W n d m b p (k-1) * (if k = 0 then 0 else b p) := by
  let A := board n d m b
  let R := window n (m+d) n
  have hl (i : ℕ) (hi : i ≤ m+d) : A i \ R = window n 0 (min (d+i) (m+d)) := by
    ext x
    simp only [A,R,board,if_pos hi,mem_sdiff,mem_union,in_window]
    omega
  have hr : A p ∩ R = window n (m+d) (m+d+b p) := by
    ext x
    simp only [A,R,board,if_pos hp,mem_inter,mem_union,in_window]
    omega
  have h : ∀ i < p, A i \ R ⊆ A p := by
    intro i hi x hx
    rw [hl i (by omega)] at hx
    simp only [A,board,if_pos hp,mem_union,in_window] at hx ⊢
    omega
  unfold W
  rw [step R k (Or.inr h) (Or.inl hk),hl p hp,hr,
    card_window (by omega),card_window (by have := hb p; omega)]
  congr 2
  split <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L99-L119 (via LTS Wiki)
private lemma no_hit (hn : n = m+d+d) (hb : ∀ i, b i ≤ d) (hp : p ≤ m) :
    W n d m b p 0 = d^p := by
  induction p with
  | zero =>
    let A := board n d m b
    let _ : Unique (Assignment A 0) :=
      ⟨⟨⟨Function.Embedding.ofIsEmpty,fun i => Fin.elim0 i⟩⟩,
        fun x => Subtype.ext (Function.Embedding.ext (fun i => Fin.elim0 i))⟩
    change ways A _ 0 0 = _
    simp [ways,hits]
  | succ p ih =>
    rw [early hn hb (by omega) (by omega),ih (by omega),pow_succ]
    simp [show min (d+p) (m+d) - p = d by omega]

private lemma digit_step (hn : n = m+d+d) (hb : ∀ i, b i ≤ d) (hp : p < m) :
    W n d m b (p+1) 1 = W n d m b p 1 * (d+1) + d^p * b p := by
  rw [early hn hb (by omega) (by omega),show min (d+p) (m+d) + 1 - p = d+1 by omega]
  simp [no_hit hn hb hp.le]

private lemma tail_step (hn : n = m+d+d) (hk : 0 < k) (hkd : k < d) :
    W n d m b (m+d+(k+1)) (k+1) = W n d m b (m+d+k) k * (d-k) := by
  let R := window n (m+d) n
  have h : board n d m b (m+d+k) = R := if_neg (by omega)
  have hc : R.card = d := by rw [card_window (by omega)]; omega
  unfold W
  rw [← add_assoc,step R (k+1) (Or.inl (le_of_eq h)) (Or.inr (ge_of_eq h)),h]
  simp [hc,show k+1-(m+d+k) = 0 by omega]
  exact Or.inl rfl

end

section

variable {n d m : ℕ} {a b : ℕ → ℕ}

private lemma fillers (hn : n = m+d+d) (hb : ∀ i, b i ≤ d)
    (hz : ∀ i ≥ m, b i = 0) (p : ℕ) (h : m ≤ p) (h' : p ≤ m+d) :
    W n d m b (p+1) 1 = W n d m b p 1 * (m+d+1-p) := by
  rw [early hn hb h' (by omega),min_eq_right (by omega)]
  simp [hz p h]

/-- All p = n placements hit the entire second block. -/
private lemma finish (hn : n = m+d+d) :
    W n d m b n d = Fintype.card (Assignment (board n d m b) n) := by
  simp [W,ways,hits,univ_map_embedding,card_window (show n ≤ n by omega),
    show n - (m+d) = d by omega]

/-- Remove the common nonzero factors contributed by the two groups of filler rows. -/
private lemma strip (hd : 0 < d) (hn : n = m+d+d)
    (ha : ∀ i, a i ≤ d) (ha' : ∀ i ≥ m, a i = 0)
    (hb : ∀ i, b i ≤ d) (hb' : ∀ i ≥ m, b i = 0)
    (eq : W n d m a n d = W n d m b n d) : W n d m a m 1 = W n d m b m 1 := by
  have right (k : ℕ) (hk : 1 ≤ k) : k ≤ d →
      W n d m a (m+d+k) k = W n d m b (m+d+k) k →
      W n d m a (m+d+1) 1 = W n d m b (m+d+1) 1 := by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ h => h
    | succ k hk ih =>
      intro hk' h
      rw [tail_step hn hk hk',tail_step hn hk hk'] at h
      exact ih (by omega) (Nat.eq_of_mul_eq_mul_right (by omega) h)
  have left (p : ℕ) (hp : m ≤ p) : p ≤ m+d+1 →
      W n d m a p 1 = W n d m b p 1 → W n d m a m 1 = W n d m b m 1 := by
    induction p, hp using Nat.le_induction with
    | base => exact fun _ h => h
    | succ p hp ih =>
      intro hp' h
      rw [fillers hn ha ha' p hp (by omega),fillers hn hb hb' p hp (by omega)] at h
      exact ih (by omega) (Nat.eq_of_mul_eq_mul_right (by omega) h)
  apply left _ (by omega : m ≤ m+d+1) le_rfl
  apply right d hd le_rfl
  rwa [← hn]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L384-L407 (via LTS Wiki)
/-- Read the last digit modulo d+1 and peel off the prefix. -/
private lemma recover (hn : n = m+d+d) (ha : ∀ i, a i ≤ d) (hb : ∀ i, b i ≤ d)
    {p : ℕ} (hp : p ≤ m) (eq : W n d m a p 1 = W n d m b p 1) :
    ∀ i < p, a i = b i := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [digit_step hn ha hp,digit_step hn hb hp] at eq
    have he : d^p * a p ≡ d^p * b p [MOD d+1] := by
      rw [← Nat.mul_modulus_add_modEq_iff (b := W n d m a p 1),eq,
        Nat.mul_modulus_add_modEq_iff]
    have hc : (d+1).Coprime d := Nat.coprime_self_add_left.mpr (by simp)
    have h := (Nat.ModEq.cancel_left_of_coprime (hc.pow_right p) he).eq_of_lt_of_lt
      (Nat.lt_succ_of_le (ha p)) (Nat.lt_succ_of_le (hb p))
    rw [h] at eq
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih (by omega) (Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel eq)) i hi
    · exact h

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-239152.lean#L441-L464 (via LTS Wiki)
/-- Finite form, with independent choices of alphabet size and word length. -/
theorem digit_bound {n d m : ℕ} (hd : 0 < d) (hn : n = m + d + d) :
    (d+1)^m ≤ ((univ : Finset (Fin n → Fin n → Bool)).image
      (fun M => (Matrix.of (fun i j => if M i j then (1 : ℕ) else 0)).permanent)).card := by
  classical
  let digit (a : Fin m → Fin (d+1)) (j : ℕ) := if h : j < m then (a ⟨j,h⟩).val else 0
  let B (a : Fin m → Fin (d+1)) (x j : Fin n) := decide (x ∈ board n d m (digit a) j.val)
  let val (M : Fin n → Fin n → Bool) :=
    (Matrix.of (fun i j => if M i j then (1:ℕ) else 0)).permanent
  let S := (univ : Finset (Fin n → Fin n → Bool)).image val
  let embed (a : Fin m → Fin (d+1)) : S := ⟨val (B a),mem_image_of_mem _ (mem_univ _)⟩
  have hb (a : Fin m → Fin (d+1)) (j : ℕ) : digit a j ≤ d := by unfold digit; split <;> omega
  have hz (a : Fin m → Fin (d+1)) (j : ℕ) (h : m ≤ j) : digit a j = 0 :=
    dif_neg (not_lt.mpr h)
  have hv (a : Fin m → Fin (d+1)) : val (B a) = W n d m (digit a) n d := by
    rw [finish hn,← permanent_count]
    simp [val,B]
  have hinj : Function.Injective embed := by
    intro a b h
    have he : val (B a) = val (B b) := congrArg Subtype.val h
    rw [hv,hv] at he
    have h' := strip hd hn (hb a) (hz a) (hb b) (hz b) he
    funext i
    apply Fin.ext
    simpa [digit,i.isLt] using recover hn (hb a) (hb b) le_rfl h' i i.isLt
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective embed hinj

private theorem large_image {n d m : ℕ} (hd : 0 < d) (hn : n = m + d + d) :
    d^m ≤ ((univ : Finset (Fin n → Fin n → Bool)).image
      (fun M => (Matrix.of (fun i j => if M i j then (1 : ℕ) else 0)).permanent)).card :=
  (Nat.pow_le_pow_left (Nat.le_succ d) m).trans (digit_bound hd hn)

open Filter in
theorem every_exponent {c : ℝ} (hc : 0 < c) (h : c < 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (c * n) ≤ ((univ : Finset (Fin n → Fin n → Bool)).image
      (fun M => (Matrix.of (fun i j => if M i j then (1 : ℕ) else 0)).permanent)).card := by
  let r := (c+1)/2
  have hr : 0 < r := by unfold r; linarith
  have hs : 0 < 1-r := by unfold r; linarith
  have ht := (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (4/(1-r)))] with n hn hx
  change 4/(1-r) ≤ (n:ℝ)^(1-r) at hx
  let d := ⌈(n:ℝ)^r⌉₊
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha := Real.one_le_rpow hn' hr.le
  have hd : (n:ℝ)^r ≤ d := Nat.le_ceil _
  have hd' : 0 < d := by exact_mod_cast (zero_lt_one.trans_le (ha.trans hd))
  have hy := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mp hx) (zero_le_one.trans ha)
  rw [← mul_assoc _ _ (1-r), ← Real.rpow_add (by linarith : 0 < (n:ℝ)),
    add_sub_cancel,Real.rpow_one] at hy
  have hz : r*n + d + d ≤ (n:ℝ) := by
    have : (d:ℝ) < (n:ℝ)^r+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith
  have hl : d+d ≤ n := by exact_mod_cast (show (d:ℝ)+d ≤ n by nlinarith)
  let m := n-(d+d)
  have hm : n = m+d+d := by unfold m; omega
  have hm' : (n:ℝ) = (m:ℝ)+d+d := by exact_mod_cast hm
  calc
    _ ≤ (n:ℝ)^(r*(m:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hn'
      have hc' : c ≤ r*r := by unfold r; nlinarith [sq_nonneg (1-c)]
      nlinarith [mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) n),
        mul_le_mul_of_nonneg_left (show r*n ≤ (m:ℝ) by linarith) hr.le]
    _ ≤ (d:ℝ)^m := by rw [Real.rpow_mul_natCast (by positivity)]; gcongr
    _ ≤ _ := by exact_mod_cast large_image hd' hm

end PermanentDigits

theorem OMA.solution : type_of% @OMA.S_mo_239152.main :=
  ⟨1/2, by norm_num, PermanentDigits.every_exponent (by norm_num) (by norm_num)⟩
