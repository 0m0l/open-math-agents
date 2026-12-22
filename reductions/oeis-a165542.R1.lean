import OMAStatements.S_oeis_a165542

-- Credit: @perturbedmuffin
namespace OMA.R_oeis_a165542_R1

open OMA.S_oeis_a165542

/-- Count descendants in the maximum-insertion tree. D(l) is a decreasing active suffix.
T(h,l,m) consists of decreasing blocks of high, low, and middle values, respectively.
A transition is counted once per legal insertion gap, including coincident child labels. -/
def H1 : Prop :=
  let State := ℕ ⊕ (ℕ × ℕ × ℕ)
  let D : ℕ → State := Sum.inl
  let T : ℕ → ℕ → ℕ → State := fun h l m => Sum.inr (h,l,m)
  let step (f : State → ℕ) (x : State) : ℕ :=
    match x with
    | .inl 0 => f (D 1)
    | .inl (l+1) =>
        (∑ j ∈ Finset.range (l+1), f (D (j+2))) + f (T 0 (l+1) 1)
    | .inr (h,l,m) =>
        (∑ j ∈ Finset.range (h+1), f (T (j+1) l m)) +
        (∑ j ∈ Finset.range (l-1), f (T 1 (j+1) m)) +
        f (T 0 l (m+1)) +
        (∑ j ∈ Finset.range (m-1), f (D (j+2))) + f (T 0 m 1)
  let paths := Nat.rec (motive := fun _ => State → ℕ) (fun _ => 1) (fun _ => step)
  ∀ n, a n = paths n (D 0)

/-- Parity windows of the explicit tree span the whole binary vector space on each
dyadic residue class. A nonzero binary linear functional must take an odd value. -/
def H2 : Prop :=
  let State := ℕ ⊕ (ℕ × ℕ × ℕ)
  let D : ℕ → State := Sum.inl
  let T : ℕ → ℕ → ℕ → State := fun h l m => Sum.inr (h,l,m)
  let step (f : State → ℕ) (x : State) : ℕ :=
    match x with
    | .inl 0 => f (D 1)
    | .inl (l+1) =>
        (∑ j ∈ Finset.range (l+1), f (D (j+2))) + f (T 0 (l+1) 1)
    | .inr (h,l,m) =>
        (∑ j ∈ Finset.range (h+1), f (T (j+1) l m)) +
        (∑ j ∈ Finset.range (l-1), f (T 1 (j+1) m)) +
        f (T 0 l (m+1)) +
        (∑ j ∈ Finset.range (m-1), f (D (j+2))) + f (T 0 m 1)
  let paths := Nat.rec (motive := fun _ => State → ℕ) (fun _ => 1) (fun _ => step)
  ∀ d s r : ℕ, r < 2^s → ∀ v : Fin (d+1) → ℤ, (∃ i, ¬ (2:ℤ) ∣ v i) →
    ∃ t : ℕ, ¬ (2:ℤ) ∣ ∑ i : Fin (d+1), v i * (paths (r + 2^s*t + i) (D 0) : ℤ)


lemma insertMaximumContains {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin (n+1))
    (τ : Equiv.Perm (Fin (n+1))) (hmax : τ s = Fin.last n)
    (hold : ∀ i, τ (s.succAbove i) = (σ i).castSucc)
    (p : Fin 4 → Fin 4) (hp : ∀ i : Fin 3, p i.succ < p 0) :
    Contains τ p ↔ Contains σ p ∨ ∃ g : Fin 3 → Fin n,
      StrictMono g ∧ (∀ i, s ≤ (g i).castSucc) ∧
        ∀ x y, σ (g x) < σ (g y) ↔ p x.succ < p y.succ := by
  have hmono := Fin.strictMono_succAbove s
  constructor
  · rintro ⟨f,hf,hpat⟩
    by_cases h : f 0 = s
    · right
      have hgt (i : Fin 3) : s < f i.succ := h ▸ hf i.succ_pos
      choose g hg using fun i : Fin 3 => Fin.exists_succAbove_eq_iff.mpr (hgt i).ne'
      refine ⟨g, fun i j hij => hmono.lt_iff_lt.mp ?_,
        fun i => (Fin.lt_succAbove_iff_le_castSucc _ _).mp ?_, ?_⟩
      · rw [hg,hg]; exact hf (Fin.succ_lt_succ_iff.mpr hij)
      · rw [hg]; exact hgt i
      · intro i j
        have hxy := hpat i.succ j.succ
        simpa only [← hg i, ← hg j, hold, Fin.castSucc_lt_castSucc_iff] using hxy
    · left
      have hskip (x : Fin 4) : f x ≠ s := by
        cases x using Fin.cases with
        | zero => exact h
        | succ x =>
          intro hx
          have hlt := (hpat x.succ 0).mpr (hp x)
          rw [hx,hmax] at hlt
          exact (not_lt_of_ge (Fin.le_last _)) hlt
      choose g hg using fun x : Fin 4 => Fin.exists_succAbove_eq_iff.mpr (hskip x)
      refine ⟨g,fun x y hy => hmono.lt_iff_lt.mp ?_,?_⟩
      · rw [hg,hg]; exact hf hy
      · intro x y
        simpa only [← hg x, ← hg y, hold, Fin.castSucc_lt_castSucc_iff] using hpat x y
  · rintro (⟨f,hf,hpatt⟩ | ⟨g,hg,hs,hpat⟩)
    · refine ⟨fun i => s.succAbove (f i), hmono.comp hf, ?_⟩
      simpa only [hold, Fin.castSucc_lt_castSucc_iff] using hpatt
    · let f : Fin 4 → Fin (n+1) := Fin.cons s (fun i => s.succAbove (g i))
      have hf0 : f 0 = s := rfl
      have hfs (i : Fin 3) : f i.succ = s.succAbove (g i) := rfl
      refine ⟨f,?_,?_⟩
      · intro x y hxy
        cases x using Fin.cases with
        | zero =>
          cases y using Fin.cases with
          | zero => exact (lt_irrefl _ hxy).elim
          | succ y => exact (Fin.lt_succAbove_iff_le_castSucc _ _).mpr (hs y)
        | succ x =>
          cases y using Fin.cases with
          | zero => exact (not_lt_of_ge (Fin.zero_le _) hxy).elim
          | succ y => exact hmono (hg (Fin.succ_lt_succ_iff.mp hxy))
      · intro x y
        cases x using Fin.cases with
        | zero =>
          cases y using Fin.cases with
          | zero => simp
          | succ y => simp [hf0,hfs,hmax,hold,not_lt_of_gt (hp y), Fin.le_last]
        | succ x =>
          cases y using Fin.cases with
          | zero => simp [hf0,hfs,hmax,hold,hp]
          | succ y => simpa [hfs,hold] using hpat x y

lemma insertionPermutation {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin (n+1)) :
    ∃ τ : Equiv.Perm (Fin (n+1)), τ s = Fin.last n ∧
      ∀ i, τ (s.succAbove i) = (σ i).castSucc := by
  refine ⟨((finSuccEquiv' s).trans (Equiv.optionCongr σ)).trans (finSuccEquiv' (Fin.last n)).symm, ?_, ?_⟩
  · simp
  · intro i; simp

lemma insertionClassStep {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin (n+1))
    (τ : Equiv.Perm (Fin (n+1))) (hmax : τ s = Fin.last n)
    (hold : ∀ i, τ (s.succAbove i) = (σ i).castSucc) :
    (¬ Contains τ p4231 ∧ ¬ Contains τ p4123) ↔
      (¬ Contains σ p4231 ∧ ¬ Contains σ p4123) ∧
      (∀ g : Fin 3 → Fin n, StrictMono g → (∀ i, s ≤ (g i).castSucc) →
        ¬ (∀ x y, σ (g x) < σ (g y) ↔ p4231 x.succ < p4231 y.succ) ∧
        ¬ (∀ x y, σ (g x) < σ (g y) ↔ p4123 x.succ < p4123 y.succ)) := by
  rw [insertMaximumContains σ s τ hmax hold p4231 (by decide),
    insertMaximumContains σ s τ hmax hold p4123 (by decide)]
  aesop

lemma insertionEquivalence (n : ℕ) :
    ∃ E : (Equiv.Perm (Fin n) × Fin (n+1)) ≃ Equiv.Perm (Fin (n+1)),
      ∀ σ s, (E (σ,s)) s = Fin.last n ∧
      ∀ i, (E (σ,s)) (s.succAbove i) = (σ i).castSucc := by
  classical
  choose ins hmax hold using fun (σ : Equiv.Perm (Fin n)) (s : Fin (n+1)) => insertionPermutation σ s
  let I (z : Equiv.Perm (Fin n) × Fin (n+1)) := ins z.1 z.2
  have hinj : Function.Injective I := by
    rintro ⟨σ,s⟩ ⟨ρ,t⟩ he
    change ins σ s = ins ρ t at he
    have hst : s=t := (ins σ s).injective ((hmax σ s).trans (by simpa [he] using (hmax ρ t).symm))
    subst t
    have hσ : σ=ρ := by
      apply Equiv.ext
      intro i
      apply Fin.castSucc_injective n
      exact (hold σ s i).symm.trans (he ▸ hold ρ s i)
    simp [hσ]
  have hbij : Function.Bijective I := (Fintype.bijective_iff_injective_and_card I).mpr
    ⟨hinj,by simp [Fintype.card_perm, Nat.factorial_succ, Nat.mul_comm]⟩
  exact ⟨Equiv.ofBijective I hbij, fun σ s => ⟨hmax σ s,hold σ s⟩⟩

open Classical

lemma enumerateByLastInsertion (n : ℕ) :
    a (n+1) = ∑ σ : Equiv.Perm (Fin n), ∑ s : Fin (n+1),
      if (¬ Contains σ p4231 ∧ ¬ Contains σ p4123) ∧
        (∀ g : Fin 3 → Fin n, StrictMono g → (∀ i, s ≤ (g i).castSucc) →
        ¬ (∀ x y, σ (g x) < σ (g y) ↔ p4231 x.succ < p4231 y.succ) ∧
        ¬ (∀ x y, σ (g x) < σ (g y) ↔ p4123 x.succ < p4123 y.succ))
      then 1 else 0 := by
  classical
  let wt (τ : Equiv.Perm (Fin (n+1))) : ℕ := if ¬ Contains τ p4231 ∧ ¬ Contains τ p4123 then 1 else 0
  obtain ⟨E,hE⟩ := insertionEquivalence n
  calc
    a (n+1) = ∑ τ : Equiv.Perm (Fin (n+1)), wt τ := by
      simp [a, wt, Set.ncard_eq_toFinset_card']
    _ = ∑ z : Equiv.Perm (Fin n) × Fin (n+1), wt (E z) := (Equiv.sum_comp E wt).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro s _
      unfold wt
      simp only [insertionClassStep σ s (E (σ,s)) (hE σ s).1 (hE σ s).2]

lemma twoDescendingBlocks {n : ℕ} {α : Type*} [LinearOrder α] (x : Fin n → α)
    (hx : Function.Injective x) (s : Fin n) (hleft : ∃ l, l < s)
    (hmax : ∀ i, i ≠ s → x i < x s) :
    (∀ i j k, i < j → j < k → ¬ (x i < x j ∧ (x j < x k ∨ x k < x i))) ↔
      (∀ i j, i < j → j < s → x j < x i) ∧
      (∀ i j, s ≤ i → i < j → x j < x i) ∧
      (∀ i j, i < s → s ≤ j → x i < x j) := by
  obtain ⟨l, hl⟩ := hleft
  constructor
  · intro avoid
    have hcross (i j : Fin n) (hi : i < s) (hj : s ≤ j) : x i < x j := by
      rcases hj.eq_or_lt with rfl | hj
      · exact hmax _ hi.ne
      · apply lt_of_not_ge
        intro hji
        have hne : x j ≠ x i := hx.ne (hi.trans hj).ne'
        exact avoid i s j hi hj ⟨hmax _ hi.ne, Or.inr (lt_of_le_of_ne hji hne)⟩
    refine ⟨?_,?_,hcross⟩
    · intro i j hij hjs
      apply lt_of_not_ge
      intro hle
      exact avoid i j s hij hjs ⟨lt_of_le_of_ne hle (hx.ne hij.ne), Or.inl (hmax _ hjs.ne)⟩
    · intro i j hsi hij
      apply lt_of_not_ge
      intro hle
      exact avoid l i j (hl.trans_le hsi) hij
        ⟨hcross l i hl hsi, Or.inl (lt_of_le_of_ne hle (hx.ne hij.ne))⟩
  · rintro ⟨hlo,hhi,hcross⟩ i j k hij hjk ⟨hij',hbad⟩
    have hs : s ≤ j := by_contra fun h => (hlo _ _ hij (lt_of_not_ge h)).not_gt hij'
    have his : i < s := by_contra fun h => (hhi _ _ (le_of_not_gt h) hij).not_gt hij'
    rcases hbad with hjk' | hki
    · exact (hhi _ _ hs hjk).not_gt hjk'
    · exact (hcross _ _ his (hs.trans hjk.le)).not_gt hki

lemma polynomialWindowFactor {d : ℕ} (c : Fin (d+1) → Polynomial ℤ)
    (hc : ∃ i, c i ≠ 0) :
    ∃ r s : ℕ, ∃ v : Fin (d+1) → ℤ, (∃ i, ¬ (2:ℤ) ∣ v i) ∧
      ∀ i, (c i).eval (r:ℤ) = (2:ℤ)^s * v i := by
  classical
  obtain ⟨j, hj⟩ := hc
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (c j).eval (r:ℤ) ≠ 0 := by
    by_contra! h
    apply hj
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (show Function.Injective (fun n : ℕ => (n:ℤ)) from Nat.cast_injective)).mono
    rintro _ ⟨n,rfl⟩
    exact h n
  let x (i : Fin (d+1)) := (c i).eval (r:ℤ)
  have hex : ∃ s : ℕ, ∃ i, x i ≠ 0 ∧ padicValInt 2 (x i) = s :=
    ⟨_, j, hr, rfl⟩
  let s := Nat.find hex
  obtain ⟨k, hk, hks⟩ := Nat.find_spec hex
  have hdiv (i) : (2:ℤ)^s ∣ x i := by
    apply (padicValInt_dvd_iff_of_ne_one (by decide : 2 ≠ 1) _ _).mpr
    by_cases h : x i = 0
    · exact Or.inl h
    · exact Or.inr (Nat.find_min' hex ⟨i,h,rfl⟩)
  choose v hv using hdiv
  refine ⟨r,s,v,⟨k,?_⟩,hv⟩
  intro h
  obtain ⟨b,hb⟩ := h
  have hmore : (2:ℤ)^(s+1) ∣ x k := by
    refine ⟨b,?_⟩
    rw [hv k,hb,pow_succ,mul_assoc]
  have hle := ((padicValInt_dvd_iff_of_ne_one (by decide : 2 ≠ 1) _ _).mp hmore).resolve_left hk
  change padicValInt 2 (x k) = s at hks
  omega

lemma residue_obstruction {d : ℕ} (f : ℕ → ℤ) (c : Fin (d+1) → Polynomial ℤ)
    (rec : ∀ n : ℕ, ∑ i : Fin (d+1), (c i).eval (n:ℤ) * f (n+i) = 0)
    (r s : ℕ) (v : Fin (d+1) → ℤ)
    (fact : ∀ i, (c i).eval (r:ℤ) = (2:ℤ)^s * v i) (t : ℕ) :
    (2:ℤ) ∣ ∑ i : Fin (d+1), v i * f (r % 2^(s+1)+2^(s+1)*t+i) := by
  let m := 2^(s+1)
  let n := r % m + m*t
  have step : (2:ℤ)^(s+1) ∣ (n:ℤ) - (r:ℤ) := by
    refine ⟨(t:ℤ) - (r / m : ℕ), ?_⟩
    have hsplit : ((r % m : ℕ) : ℤ) + (m:ℤ) * (r / m : ℕ) = (r:ℤ) := by
      exact_mod_cast Nat.mod_add_div r m
    change ((r % m + m*t : ℕ) : ℤ) - (r:ℤ) = _
    simp only [Nat.cast_add, Nat.cast_mul]
    have hm : (m:ℤ) = (2:ℤ)^(s+1) := by simp [m]
    rw [← hm]
    linear_combination hsplit
  have divs (i : Fin (d+1)) := step.trans (Polynomial.sub_dvd_eval_sub (n:ℤ) (r:ℤ) (c i))
  choose q hq using divs
  have hre (i : Fin (d+1)) :
      (c i).eval (n:ℤ) = (2:ℤ)^s*(v i+2*q i) := by
    have h := hq i
    rw [fact i, pow_succ] at h
    linear_combination h
  have hr := rec n
  simp_rw [hre, mul_assoc] at hr
  rw [← Finset.mul_sum] at hr
  have hzero := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ (by norm_num))
  refine ⟨-(∑ i : Fin (d+1), q i * f (n+i)), ?_⟩
  change ∑ i : Fin (d+1), v i * f (n+i) = _
  simp_rw [add_mul, mul_assoc] at hzero
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hzero
  linarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma modulus_two_width_four :
  let State := ℕ ⊕ (ℕ × ℕ × ℕ)
  let D : ℕ → State := Sum.inl
  let T : ℕ → ℕ → ℕ → State := fun h l m => Sum.inr (h,l,m)
  let step (f : State → ℕ) (x : State) : ℕ :=
    match x with
    | .inl 0 => f (D 1)
    | .inl (l+1) =>
        (∑ j ∈ Finset.range (l+1), f (D (j+2))) + f (T 0 (l+1) 1)
    | .inr (h,l,m) =>
        (∑ j ∈ Finset.range (h+1), f (T (j+1) l m)) +
        (∑ j ∈ Finset.range (l-1), f (T 1 (j+1) m)) +
        f (T 0 l (m+1)) +
        (∑ j ∈ Finset.range (m-1), f (D (j+2))) + f (T 0 m 1)
  let paths := Nat.rec (motive := fun _ => State → ℕ) (fun _ => 1) (fun _ => step)
  ∀ r : ℕ, r < 2 → ∀ v : Fin 4 → ℤ, (∃ i, ¬ (2:ℤ) ∣ v i) →
    ∃ t : Fin 6, ¬ (2:ℤ) ∣ ∑ i : Fin 4, v i * (paths (r + 2*t.val + i.val) (D 0) : ℤ) := by
  extract_lets State D T step paths
  let pref : List ℕ := [1,1,0,0,0,1,0,1,0,0,0,0,1,0,1]
  have data : ∀ s : Fin 15, (paths s.val (D 0) : ZMod 2) = (pref.getD s.val 0 : ℕ) := by
    decide +revert
  have check : ∀ r : Fin 2, ∀ u : Fin 4 → ZMod 2, (∃ i, u i ≠ 0) →
      ∃ t : Fin 6, (∑ i : Fin 4, u i * (pref.getD (r.val+2*t.val+i.val) 0 : ℕ)) ≠ 0 := by
    decide +revert
  intro r hr v hv
  obtain ⟨i,hi⟩ := hv
  have hzi : (v i : ZMod 2) ≠ 0 := fun h => hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h)
  obtain ⟨t,ht⟩ := check ⟨r,hr⟩ (fun j => (v j : ZMod 2)) ⟨i,hzi⟩
  refine ⟨t,fun hd => ht ?_⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
  push_cast at hz
  convert hz using 1
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z : ZMod 2 => (v j : ZMod 2)*z) (data ⟨r+2*t.val+j.val,by omega⟩).symm


lemma missing_word_from_residue (bits : ℕ → Bool) {M r ℓ : ℕ} (hM : 0 < M) (hr : r < M)
    (bad : Fin ℓ → Bool)
    (absent : ∀ n : ℕ, n%M = r → ¬ ∀ t : Fin ℓ, bits (n+t.val) = bad t) :
    ∃ N : ℕ, ∃ w : Fin N → Bool, ∀ n : ℕ, ¬ ∀ j : Fin N, bits (n+j.val) = w j := by
  let P := M * ℓ + 1
  have hP : ℓ ≤ P := le_trans (Nat.le_mul_of_pos_left ℓ hM) (by dsimp [P]; omega)
  let w (j : Fin (M*P)) := if h : j.val%P < ℓ then bad ⟨j.val%P,h⟩ else false
  refine ⟨M*P,w,?_⟩
  intro n occurs
  let shift := M - n%M + r
  let i := shift%M
  have hi : i < M := Nat.mod_lt _ hM
  have hmod : (n+i*P)%M = r := by
    have h1 : n+i*P = (i*ℓ)*M + (n+i) := by dsimp [P]; ring
    have h2 : n+shift = (n/M+1)*M+r := by
      dsimp [shift]
      rw [Nat.add_mul,one_mul, Nat.mul_comm (n/M) M]
      have hsmall := Nat.mod_lt n hM
      have hdiv := Nat.mod_add_div n M
      omega
    rw [h1, Nat.mul_add_mod_self_right, show (n+i)%M = (n+shift)%M from Nat.add_mod_mod n shift M,
      h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  apply absent (n+i*P) hmod
  intro t
  have htP := t.isLt.trans_le hP
  have hl : i*P+t.val < (i+1)*P := by rw [Nat.succ_mul]; omega
  let j : Fin (M*P) := ⟨i*P+t.val, hl.trans_le (Nat.mul_le_mul_right _ (by omega))⟩
  have hj : j.val%P = t.val := by
    change (i*P+t.val)%P = t.val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt htP]
  have hw : w j = bad t := by simp [w,hj,t.isLt]
  exact (show bits (n+i*P+t.val) = bits (n+j.val) by dsimp [j]; rw [Nat.add_assoc]).trans ((occurs j).trans hw)

lemma rank_of_every_parity_word (f : ℕ → ℕ)
    (words : ∀ L : ℕ, ∀ w : Fin L → Bool, ∃ n : ℕ, ∀ j : Fin L,
      decide (f (n+j.val) % 2 = 1) = w j) :
    ∀ d s r : ℕ, r < 2^s → ∀ v : Fin (d+1) → ℤ, (∃ i, ¬ (2:ℤ) ∣ v i) →
      ∃ t : ℕ, ¬ (2:ℤ) ∣ ∑ i : Fin (d+1), v i * (f (r + 2^s*t + i) : ℤ) := by
  classical
  intro d s r hr v hv
  obtain ⟨j,hv⟩ := hv
  let bits (n : ℕ) := decide (f n %2 = 1)
  let bad (i : Fin (d+1)) := decide (i=j)
  obtain ⟨n,hn,hword⟩ : ∃ n : ℕ, n%(2^s) = r ∧ ∀ i : Fin (d+1), bits (n+i.val) = bad i := by
    by_contra! h
    obtain ⟨L,w,hno⟩ := missing_word_from_residue bits (by positivity : 0 < 2^s) hr bad
      (fun n hn eqn => by obtain ⟨i,hi⟩ := h n hn; exact hi (eqn i))
    obtain ⟨n,hn⟩ := words L w
    exact hno n hn
  refine ⟨n / (2^s),?_⟩
  have hindex := Nat.mod_add_div n (2^s)
  rw [hn] at hindex
  rw [hindex]
  intro htot
  have hrest : (2:ℤ) ∣ ∑ i ∈ Finset.univ.erase j, v i * (f (n+i) : ℤ) := by
    apply Finset.dvd_sum
    intro i hi
    have hne := Finset.ne_of_mem_erase hi
    have hb : ¬ f (n+i) %2 = 1 := by simpa [bits,bad,hne] using hword i
    have heven : 2 ∣ f (n+i) := by omega
    apply dvd_mul_of_dvd_right _ _
    exact_mod_cast heven
  have hj : f (n+j) % 2 = 1 := by simpa [bits,bad] using hword j
  have hj' : ¬ (2:ℤ) ∣ (f (n+j):ℤ) := by exact_mod_cast (by omega : ¬ 2 ∣ f (n+j))
  rw [← Finset.sum_erase_add Finset.univ (fun i => v i * (f (n+i):ℤ)) (Finset.mem_univ j)] at htot
  have hprod := (dvd_add_right hrest).mp htot
  exact ((by norm_num : Prime (2:ℤ)).dvd_mul.mp hprod).elim hv hj'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a165542.main := by
  intro hcount hrank
  rintro ⟨d,c,hnz,hrec⟩
  simp only [H1] at hcount
  obtain ⟨r,s,v,hv,hfact⟩ := polynomialWindowFactor c hnz
  obtain ⟨t,ht⟩ := hrank d (s+1) (r % 2^(s+1))
    (Nat.mod_lt _ (by positivity)) v hv
  exact ht (by
    have h := residue_obstruction (fun n => (a n : ℤ)) c hrec r s v hfact t
    simpa only [hcount] using h)

end OMA.R_oeis_a165542_R1
