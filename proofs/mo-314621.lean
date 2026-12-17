import OMAStatements.S_mo_314621

namespace OMA.P_mo_314621

open OMA.S_mo_314621

/-! ### Section 1: Basic properties of `InfSet`, `SubInf`, and `prefixInf` -/

private theorem infSet_le_val (A : InfSet) : ∀ i : Nat, i ≤ A.val i
  | 0 => Nat.zero_le _
  | i + 1 =>
    have h1 : i ≤ A.val i := infSet_le_val A i
    have h2 : A.val i < A.val (i + 1) := A.strictMono i (i + 1) (Nat.lt_succ_self i)
    Nat.lt_of_le_of_lt h1 h2

private theorem infSet_min (A : InfSet) :
    InRange A (A.val 0) ∧ ∀ y : Nat, y < A.val 0 → ¬ InRange A y := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  intro y hy ⟨i, hi⟩
  cases i with
  | zero => exact Nat.lt_irrefl _ (hi ▸ hy)
  | succ k =>
    have hlt : A.val 0 < A.val (k + 1) := A.strictMono 0 (k + 1) (Nat.zero_lt_succ k)
    rw [hi] at hlt
    exact Nat.lt_asymm hy hlt

private def tailInf (A : InfSet) : InfSet where
  val i := A.val (i + 1)
  strictMono i j hij := A.strictMono (i + 1) (j + 1) (Nat.succ_lt_succ hij)

private theorem inRange_tailInf (A : InfSet) (x : Nat) :
    InRange (tailInf A) x ↔ InRange A x ∧ A.val 0 < x := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i + 1, rfl⟩, A.strictMono 0 (i + 1) (Nat.zero_lt_succ i)⟩
  · rintro ⟨⟨i, rfl⟩, hlt⟩
    cases i with
    | zero => exact False.elim (Nat.lt_irrefl _ hlt)
    | succ k => exact ⟨k, rfl⟩

private theorem subInf_refl (A : InfSet) : SubInf A A :=
  fun _ h => h

private theorem subInf_trans {A B C : InfSet} (hAB : SubInf A B) (hBC : SubInf B C) :
    SubInf A C :=
  fun n hn => hBC n (hAB n hn)

private theorem subInf_tailInf (A : InfSet) : SubInf (tailInf A) A :=
  fun x hx => ((inRange_tailInf A x).mp hx).1

private theorem exists_least (P : Nat → Prop) (h : ∃ n : Nat, P n) :
    ∃ m : Nat, P m ∧ ∀ k : Nat, k < m → ¬ P k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k : Nat, k < n ∧ P k
    · rcases hlt with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · refine ⟨n, hn, ?_⟩
      intro k hkn hk
      exact hlt ⟨k, hkn, hk⟩

private noncomputable def leastGe (P : Nat → Prop) (hInf : ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ P n)
    (m : Nat) : Nat :=
  Classical.choose (exists_least (fun n => m ≤ n ∧ P n) (hInf m))

private theorem leastGe_spec (P : Nat → Prop) (hInf : ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ P n)
    (m : Nat) :
    (m ≤ leastGe P hInf m ∧ P (leastGe P hInf m)) ∧
    ∀ k : Nat, k < leastGe P hInf m → ¬ (m ≤ k ∧ P k) :=
  Classical.choose_spec (exists_least (fun n => m ≤ n ∧ P n) (hInf m))

private noncomputable def enumPred (P : Nat → Prop)
    (hInf : ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ P n) : Nat → Nat
  | 0 => leastGe P hInf 0
  | k + 1 => leastGe P hInf (enumPred P hInf k + 1)

private theorem enumPred_mem (P : Nat → Prop)
    (hInf : ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ P n) : ∀ k : Nat, P (enumPred P hInf k)
  | 0 => (leastGe_spec P hInf 0).1.2
  | k + 1 => (leastGe_spec P hInf (enumPred P hInf k + 1)).1.2

private theorem enumPred_step_lt (P : Nat → Prop)
    (hInf : ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ P n) (k : Nat) :
    enumPred P hInf k < enumPred P hInf (k + 1) :=
  (leastGe_spec P hInf (enumPred P hInf k + 1)).1.1

private theorem enumPred_strictMono (P : Nat → Prop)
    (hInf : ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ P n) :
    ∀ i j : Nat, i < j → enumPred P hInf i < enumPred P hInf j := by
  intro i j hij
  induction hij with
  | refl => exact enumPred_step_lt P hInf i
  | step _ ih => exact Nat.lt_trans ih (enumPred_step_lt P hInf _)

private noncomputable def infSetOfPred (P : Nat → Prop)
    (hInf : ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ P n) : InfSet where
  val := enumPred P hInf
  strictMono := enumPred_strictMono P hInf

private theorem inRange_infSetOfPred (P : Nat → Prop)
    (hInf : ∀ m : Nat, ∃ n : Nat, m ≤ n ∧ P n) (x : Nat) :
    InRange (infSetOfPred P hInf) x ↔ P x := by
  constructor
  · rintro ⟨i, rfl⟩
    exact enumPred_mem P hInf i
  · intro hx
    have hex : ∃ i : Nat, x ≤ (infSetOfPred P hInf).val i :=
      ⟨x, infSet_le_val (infSetOfPred P hInf) x⟩
    rcases exists_least (fun i => x ≤ (infSetOfPred P hInf).val i) hex with ⟨i, hle, hmin⟩
    cases i with
    | zero =>
      have hge : (infSetOfPred P hInf).val 0 ≤ x := by
        apply Classical.byContradiction; intro hgt
        have hlt : x < leastGe P hInf 0 := Nat.lt_of_not_ge hgt
        exact (leastGe_spec P hInf 0).2 x hlt ⟨Nat.zero_le x, hx⟩
      exact ⟨0, Nat.le_antisymm hge hle⟩
    | succ k =>
      have hklt : (infSetOfPred P hInf).val k < x :=
        Nat.lt_of_not_ge (hmin k (Nat.lt_succ_self k))
      have hge : (infSetOfPred P hInf).val (k + 1) ≤ x := by
        apply Classical.byContradiction; intro hgt
        have hlt : x < leastGe P hInf (enumPred P hInf k + 1) := Nat.lt_of_not_ge hgt
        exact (leastGe_spec P hInf (enumPred P hInf k + 1)).2 x hlt ⟨hklt, hx⟩
      exact ⟨k + 1, Nat.le_antisymm hge hle⟩

private theorem prefixInf_length (C : InfSet) : ∀ k : Nat, (prefixInf C k).length = k
  | 0 => rfl
  | k + 1 => by
    simp [prefixInf, prefixInf_length C k]

private theorem prefixInf_getElem (C : InfSet) :
    ∀ (k i : Nat) (hi : i < (prefixInf C k).length), (prefixInf C k)[i] = C.val i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    have hlen : (prefixInf C k).length = k := prefixInf_length C k
    have hi' : i < k + 1 := by simpa [prefixInf, hlen] using hi
    cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with
    | inl hlt =>
      have hlt' : i < (prefixInf C k).length := hlen.symm ▸ hlt
      simp only [prefixInf, List.getElem_append_left hlt']
      exact prefixInf_getElem C k i hlt'
    | inr heq =>
      subst i
      have hge : (prefixInf C k).length ≤ k := Nat.le_of_eq hlen
      simp only [prefixInf, List.getElem_append_right hge, hlen, Nat.sub_self,
        List.getElem_singleton]

private theorem mem_prefixInf (C : InfSet) :
    ∀ (k x : Nat), x ∈ prefixInf C k ↔ ∃ i : Nat, i < k ∧ C.val i = x
  | 0, _ => by
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
  | k + 1, x => by
    simp only [prefixInf, List.mem_append, List.mem_singleton, mem_prefixInf C k]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with
      | inl hlt => exact Or.inl ⟨i, hlt, rfl⟩
      | inr heq => subst heq; exact Or.inr rfl

private theorem prefixInf_strictInc (C : InfSet) (k : Nat) : StrictIncList (prefixInf C k) := by
  intro i j hi hj hij
  rw [prefixInf_getElem C k i hi, prefixInf_getElem C k j hj]
  exact C.strictMono i j hij

private theorem prefixInf_inRange {C B : InfSet} (hCB : SubInf C B) (k : Nat) :
    ListInRange (prefixInf C k) B := by
  intro x hx
  rcases (mem_prefixInf C k x).mp hx with ⟨i, _, rfl⟩
  exact hCB (C.val i) ⟨i, rfl⟩

private theorem prefixInf_isPrefix (C : InfSet) {j k : Nat} (hjk : j ≤ k) :
    IsPrefixList (prefixInf C j) (prefixInf C k) := by
  induction hjk with
  | refl => exact ⟨[], List.append_nil _⟩
  | @step m _ ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨r ++ [C.val m], ?_⟩
    simp [prefixInf, ← List.append_assoc, hr]

private theorem aboveList_prefixInf (C : InfSet) (k : Nat) :
    AboveList (prefixInf C k) (C.val k) := by
  intro x hx
  rcases (mem_prefixInf C k x).mp hx with ⟨i, hik, rfl⟩
  exact C.strictMono i k hik

private theorem evalClopen_det {code : List Nat → Option Bool} {C : InfSet} {c₁ c₂ : Bool}
    (h₁ : EvalClopen code C c₁) (h₂ : EvalClopen code C c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨k₁, hk₁, hlt₁⟩
  rcases h₂ with ⟨k₂, hk₂, hlt₂⟩
  cases Nat.lt_trichotomy k₁ k₂ with
  | inl hlt =>
    have hnone := hlt₂ k₁ hlt
    rw [hk₁] at hnone
    cases hnone
  | inr hge =>
    cases hge with
    | inl heq =>
      subst heq
      rw [hk₁] at hk₂
      exact Option.some.inj hk₂
    | inr hgt =>
      have hnone := hlt₁ k₂ hgt
      rw [hk₂] at hnone
      cases hnone

private theorem clopenAt_eval_aux {code : List Nat → Option Bool} {s : List Nat}
    (ht : ClopenAt code s) :
    ∀ (C : InfSet) (k : Nat),
      prefixInf C k = s →
      (∀ j : Nat, j < k → code (prefixInf C j) = none) →
      ∃ c : Bool, EvalClopen code C c := by
  induction ht with
  | leaf s c h =>
    intro C k hpre hnone
    exact ⟨c, k, hpre.symm ▸ h, hnone⟩
  | branch s h child ih =>
    intro C k hpre hnone
    have hab : AboveList s (C.val k) := hpre ▸ aboveList_prefixInf C k
    apply ih (C.val k) hab C (k + 1)
    · simp [prefixInf, hpre]
    · intro j hj
      cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with
      | inl hlt => exact hnone j hlt
      | inr heq => subst heq; exact hpre.symm ▸ h

private theorem clopenAt_eval {code : List Nat → Option Bool} (ht : ClopenAt code [])
    (C : InfSet) : ∃ c : Bool, EvalClopen code C c :=
  clopenAt_eval_aux ht C 0 rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-! ### Section 2: Pi^0_1 barrier characterization (Part 2) -/

private theorem list_max_bound (s : List Nat) : ∃ M : Nat, ∀ x : Nat, x ∈ s → x < M := by
  induction s with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons a t ih =>
    rcases ih with ⟨M, hM⟩
    refine ⟨Nat.max (a + 1) M, ?_⟩
    intro x hx
    cases hx with
    | head => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_max_left _ _)
    | tail _ ht => exact Nat.lt_of_lt_of_le (hM x ht) (Nat.le_max_right _ _)

private theorem extend_list_to_inf (s : List Nat) (B : InfSet)
    (hs : StrictIncList s) (hr : ListInRange s B) :
    ∃ C : InfSet, SubInf C B ∧ prefixInf C s.length = s := by
  rcases list_max_bound s with ⟨M, hM⟩
  let i₀ := M + 1
  let f : Nat → Nat := fun k =>
    if hk : k < s.length then s[k] else B.val (i₀ + (k - s.length))
  have hf_mono : ∀ i j : Nat, i < j → f i < f j := by
    intro i j hij
    dsimp only [f]
    by_cases hi : i < s.length
    · by_cases hj : j < s.length
      · simp only [dif_pos hi, dif_pos hj]
        exact hs i j hi hj hij
      · simp only [dif_pos hi, dif_neg hj]
        have hx : s[i] < M := hM s[i] (List.getElem_mem hi)
        have hMlt : M < B.val (i₀ + (j - s.length)) :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self M)
            (Nat.le_trans (Nat.le_add_right i₀ (j - s.length)) (infSet_le_val B _))
        exact Nat.lt_trans hx hMlt
    · have hj : ¬ j < s.length := fun hj' => hi (Nat.lt_trans hij hj')
      simp only [dif_neg hi, dif_neg hj]
      apply B.strictMono
      have hle : s.length ≤ i := Nat.le_of_not_lt hi
      exact Nat.add_lt_add_left (Nat.sub_lt_sub_right hle hij) i₀
  let C : InfSet := ⟨f, hf_mono⟩
  have hSub : SubInf C B := by
    rintro x ⟨k, rfl⟩
    dsimp only [C, f]
    by_cases hk : k < s.length
    · simp only [dif_pos hk]
      exact hr s[k] (List.getElem_mem hk)
    · simp only [dif_neg hk]
      exact ⟨i₀ + (k - s.length), rfl⟩
  have hPre : prefixInf C s.length = s := by
    apply List.ext_getElem
    · exact prefixInf_length C s.length
    · intro i hi₁ hi₂
      rw [prefixInf_getElem C s.length i hi₁]
      dsimp only [C, f]
      rw [dif_pos hi₂]
  exact ⟨C, hSub, hPre⟩

private theorem part2_barrier_char (code : List Nat → Option Bool) (ht : ClopenAt code [])
    (B : InfSet) (c : Bool) :
    IsHomogeneous code B c ↔
      ∀ s : List Nat, StrictIncList s → ListInRange s B →
        (∀ p : List Nat, p.length < s.length → IsPrefixList p s → code p = none) →
        ∀ c' : Bool, code s = some c' → c' = c := by
  constructor
  · intro hHom s hs hr hnone c' hc'
    rcases extend_list_to_inf s B hs hr with ⟨C, hCB, hpre⟩
    have hev1 : EvalClopen code C c := hHom C hCB
    have hev2 : EvalClopen code C c' := by
      refine ⟨s.length, hpre.symm ▸ hc', ?_⟩
      intro j hj
      apply hnone (prefixInf C j)
      · rw [prefixInf_length]; exact hj
      · rw [← hpre]; exact prefixInf_isPrefix C (Nat.le_of_lt hj)
    exact evalClopen_det hev2 hev1
  · intro hBar C hCB
    rcases clopenAt_eval ht C with ⟨c', hc'⟩
    rcases hc' with ⟨k, hk, hnone⟩
    have heq : c' = c := by
      apply hBar (prefixInf C k) (prefixInf_strictInc C k) (prefixInf_inRange hCB k)
      · intro p hplen hp
        rcases hp with ⟨r, hr⟩
        have hlen : p.length < k := by rwa [prefixInf_length] at hplen
        have hpeq : p = prefixInf C p.length := by
          apply List.ext_getElem
          · rw [prefixInf_length]
          · intro i hi₁ hi₂
            rw [prefixInf_getElem C p.length i hi₂]
            have hi₃ : i < (p ++ r).length := Nat.lt_of_lt_of_le hi₁ (by simp)
            have hi₄ : i < (prefixInf C k).length := hr ▸ hi₃
            have h1 : (p ++ r)[i] = p[i] := List.getElem_append_left hi₁
            have h2 : (prefixInf C k)[i] = C.val i := prefixInf_getElem C k i hi₄
            rw [← h1]
            have h3 : (p ++ r)[i]'hi₃ = (prefixInf C k)[i]'hi₄ := by
              congr 1
            rw [h3, h2]
        rw [hpeq]
        exact hnone p.length hlen
      · exact hk
    subst heq
    exact ⟨k, hk, hnone⟩

/-! ### Section 3: Cantor pairing and `encodeList` injectivity -/

private theorem mul_succ_even : ∀ n : Nat, (n * (n + 1)) % 2 = 0
  | 0 => rfl
  | n + 1 => by
    have ih := mul_succ_even n
    have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [h]
    omega

private theorem two_mul_cantorPair (a b : Nat) :
    2 * cantorPair a b = (a + b) * (a + b + 1) + 2 * b := by
  unfold cantorPair
  have hev := mul_succ_even (a + b)
  omega

private theorem sq_step (m : Nat) : (m + 1) * (m + 2) = m * (m + 1) + 2 * m + 2 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem cantorPair_inj {a₁ b₁ a₂ b₂ : Nat}
    (h : cantorPair a₁ b₁ = cantorPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h2 : (a₁ + b₁) * (a₁ + b₁ + 1) + 2 * b₁ = (a₂ + b₂) * (a₂ + b₂ + 1) + 2 * b₂ := by
    have e1 := two_mul_cantorPair a₁ b₁
    have e2 := two_mul_cantorPair a₂ b₂
    omega
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    cases Nat.lt_trichotomy (a₁ + b₁) (a₂ + b₂) with
    | inl hlt =>
      have h1 : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      have hmul : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) :=
        Nat.mul_le_mul h1 (Nat.add_le_add_right h1 1)
      have hexp := sq_step (a₁ + b₁)
      omega
    | inr hge =>
      cases hge with
      | inl heq => exact heq
      | inr hgt =>
        have h1 : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
        have hmul : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) ≤ (a₁ + b₁) * (a₁ + b₁ + 1) :=
          Nat.mul_le_mul h1 (Nat.add_le_add_right h1 1)
        have hexp := sq_step (a₂ + b₂)
        omega
  rw [hsum] at h2
  have hb : b₁ = b₂ := by omega
  have ha : a₁ = a₂ := by omega
  exact ⟨ha, hb⟩

private theorem encodeList_snoc (s : List Nat) (n : Nat) :
    encodeList (s ++ [n]) = cantorPair (encodeList s) n + 1 := by
  simp [encodeList, List.foldl_append]

private theorem list_eq_nil_or_snoc : ∀ s : List Nat, s = [] ∨ ∃ t x, s = t ++ [x]
  | [] => Or.inl rfl
  | a :: l =>
    match list_eq_nil_or_snoc l with
    | Or.inl h => Or.inr ⟨[], a, by simp [h]⟩
    | Or.inr ⟨t, x, h⟩ => Or.inr ⟨a :: t, x, by simp [h]⟩

private theorem encodeList_inj_aux :
    ∀ (n : Nat) (s₁ s₂ : List Nat), s₁.length = n → encodeList s₁ = encodeList s₂ → s₁ = s₂
  | 0, s₁, s₂, hlen, h => by
    have hs₁ : s₁ = [] := List.eq_nil_of_length_eq_zero hlen
    subst hs₁
    rcases list_eq_nil_or_snoc s₂ with rfl | ⟨t₂, x₂, rfl⟩
    · rfl
    · rw [encodeList_snoc] at h
      exact absurd h (by simp [encodeList])
  | n + 1, s₁, s₂, hlen, h => by
    rcases list_eq_nil_or_snoc s₁ with rfl | ⟨t₁, x₁, rfl⟩
    · simp at hlen
    · rcases list_eq_nil_or_snoc s₂ with rfl | ⟨t₂, x₂, rfl⟩
      · rw [encodeList_snoc] at h
        exact absurd h (by simp [encodeList])
      · rw [encodeList_snoc, encodeList_snoc] at h
        have hp : cantorPair (encodeList t₁) x₁ = cantorPair (encodeList t₂) x₂ := Nat.succ.inj h
        rcases cantorPair_inj hp with ⟨ht, hx⟩
        have hlen₁ : t₁.length = n := by simpa using hlen
        rw [encodeList_inj_aux n t₁ t₂ hlen₁ ht, hx]

private theorem encodeList_inj {s₁ s₂ : List Nat} (h : encodeList s₁ = encodeList s₂) : s₁ = s₂ :=
  encodeList_inj_aux s₁.length s₁ s₂ rfl h

/-! ### Section 4: Clopen Ramsey Run & ValidRunArith (Parts 1 & 3) -/

private def hIn (H : Nat → Prop) (s x : Nat) : Prop :=
  H (cantorPair 0 (cantorPair s x))

private def hOut (H : Nat → Prop) (s x : Nat) : Prop :=
  H (cantorPair 1 (cantorPair s x))

private def hColor (H : Nat → Prop) (s : Nat) : Prop :=
  H (cantorPair 2 s)

private def hStage (H : Nat → Prop) (s k x : Nat) : Prop :=
  H (cantorPair 3 (cantorPair s (cantorPair k x)))

private def IsMinPred (P : Nat → Prop) (a : Nat) : Prop :=
  P a ∧ ∀ y : Nat, y < a → ¬ P y

private theorem isMinPred_unique {P : Nat → Prop} {a b : Nat}
    (ha : IsMinPred P a) (hb : IsMinPred P b) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt => exact False.elim (hb.2 a hlt ha.1)
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt => exact False.elim (ha.2 b hgt hb.1)

private def ValidNodeAt (isLeaf isColor : Nat → Prop) (H : Nat → Prop) (s : Nat) : Prop :=
  (isLeaf s →
    (hColor H s ↔ isColor s) ∧
    (∀ x : Nat, hOut H s x ↔ hIn H s x)) ∧
  (¬ isLeaf s →
    (∀ x : Nat, hStage H s 0 x ↔ hIn H s x) ∧
    (∀ k a : Nat, IsMinPred (hStage H s k) a →
      (∀ x : Nat, hIn H (cantorPair s a + 1) x ↔ hStage H s k x ∧ a < x) ∧
      (∀ x : Nat, hStage H s (k + 1) x ↔ hOut H (cantorPair s a + 1) x)) ∧
    (hColor H s ↔
      ∀ m : Nat, ∃ k : Nat, m ≤ k ∧ ∃ a : Nat,
        IsMinPred (hStage H s k) a ∧ hColor H (cantorPair s a + 1)) ∧
    (∀ x : Nat, hOut H s x ↔
      ∃ k : Nat, IsMinPred (hStage H s k) x ∧
        (hColor H (cantorPair s x + 1) ↔ hColor H s)))

private def ValidRunArith (isLeaf isColor : Nat → Prop) (H : Nat → Prop) : Prop :=
  (∀ x : Nat, hIn H 0 x) ∧ ∀ s : Nat, ValidNodeAt isLeaf isColor H s

private def EvalFrom (code : List Nat → Option Bool) (s : List Nat) (C : InfSet) (c : Bool) : Prop :=
  ∃ k : Nat, code (s ++ prefixInf C k) = some c ∧
    ∀ j : Nat, j < k → code (s ++ prefixInf C j) = none

private def IsHomogAt (code : List Nat → Option Bool) (s : List Nat) (B : InfSet) (c : Bool) : Prop :=
  ∀ C : InfSet, SubInf C B → EvalFrom code s C c

private def AboveAll (s : List Nat) (A : InfSet) : Prop :=
  ∀ x : Nat, InRange A x → AboveList s x

private theorem aboveList_snoc {s : List Nat} {a x : Nat}
    (hs : AboveList s x) (ha : a < x) : AboveList (s ++ [a]) x := by
  intro y hy
  simp only [List.mem_append, List.mem_singleton] at hy
  cases hy with
  | inl h => exact hs y h
  | inr h => exact h ▸ ha

private theorem isPrefixList_refl (s : List Nat) : IsPrefixList s s :=
  ⟨[], List.append_nil s⟩

private theorem isPrefixList_trans {a b c : List Nat}
    (h1 : IsPrefixList a b) (h2 : IsPrefixList b c) : IsPrefixList a c := by
  rcases h1 with ⟨r1, rfl⟩
  rcases h2 with ⟨r2, rfl⟩
  exact ⟨r1 ++ r2, (List.append_assoc a r1 r2).symm⟩

private theorem isPrefixList_snoc_inj {s : List Nat} {a b : Nat} {t : List Nat}
    (ha : IsPrefixList (s ++ [a]) t) (hb : IsPrefixList (s ++ [b]) t) : a = b := by
  rcases ha with ⟨ra, hra⟩
  rcases hb with ⟨rb, hrb⟩
  have heq : (s ++ [a]) ++ ra = (s ++ [b]) ++ rb := hra.trans hrb.symm
  rw [List.append_assoc, List.append_assoc] at heq
  have htail := List.append_cancel_left heq
  exact List.cons.inj htail |>.1

private theorem isPrefixList_not_self_snoc (s : List Nat) (a : Nat) :
    ¬ IsPrefixList (s ++ [a]) s := by
  rintro ⟨r, hr⟩
  have hlen := congrArg List.length hr
  simp at hlen

/-- Build a packed `H : Nat → Prop` from its four component predicates. -/
private def packH (inR outR : Nat → Nat → Prop) (colR : Nat → Prop)
    (stgR : Nat → Nat → Nat → Prop) : Nat → Prop :=
  fun n =>
    (∃ s x : Nat, n = cantorPair 0 (cantorPair s x) ∧ inR s x) ∨
    (∃ s x : Nat, n = cantorPair 1 (cantorPair s x) ∧ outR s x) ∨
    (∃ s : Nat, n = cantorPair 2 s ∧ colR s) ∨
    (∃ s k x : Nat, n = cantorPair 3 (cantorPair s (cantorPair k x)) ∧ stgR s k x)

private theorem packH_in (inR outR : Nat → Nat → Prop) (colR : Nat → Prop)
    (stgR : Nat → Nat → Nat → Prop) (s x : Nat) :
    hIn (packH inR outR colR stgR) s x ↔ inR s x := by
  constructor
  · rintro (⟨s', x', h, hP⟩ | ⟨s', x', h, _⟩ | ⟨s', h, _⟩ | ⟨s', k', x', h, _⟩)
    · have h1 := (cantorPair_inj h).2
      rcases cantorPair_inj h1 with ⟨rfl, rfl⟩
      exact hP
    · exact absurd (cantorPair_inj h).1 (by decide)
    · exact absurd (cantorPair_inj h).1 (by decide)
    · exact absurd (cantorPair_inj h).1 (by decide)
  · intro hP
    exact Or.inl ⟨s, x, rfl, hP⟩

private theorem packH_out (inR outR : Nat → Nat → Prop) (colR : Nat → Prop)
    (stgR : Nat → Nat → Nat → Prop) (s x : Nat) :
    hOut (packH inR outR colR stgR) s x ↔ outR s x := by
  constructor
  · rintro (⟨s', x', h, _⟩ | ⟨s', x', h, hP⟩ | ⟨s', h, _⟩ | ⟨s', k', x', h, _⟩)
    · exact absurd (cantorPair_inj h).1 (by decide)
    · have h1 := (cantorPair_inj h).2
      rcases cantorPair_inj h1 with ⟨rfl, rfl⟩
      exact hP
    · exact absurd (cantorPair_inj h).1 (by decide)
    · exact absurd (cantorPair_inj h).1 (by decide)
  · intro hP
    exact Or.inr (Or.inl ⟨s, x, rfl, hP⟩)

private theorem packH_color (inR outR : Nat → Nat → Prop) (colR : Nat → Prop)
    (stgR : Nat → Nat → Nat → Prop) (s : Nat) :
    hColor (packH inR outR colR stgR) s ↔ colR s := by
  constructor
  · rintro (⟨s', x', h, _⟩ | ⟨s', x', h, _⟩ | ⟨s', h, hP⟩ | ⟨s', k', x', h, _⟩)
    · exact absurd (cantorPair_inj h).1 (by decide)
    · exact absurd (cantorPair_inj h).1 (by decide)
    · have h1 := (cantorPair_inj h).2
      subst h1
      exact hP
    · exact absurd (cantorPair_inj h).1 (by decide)
  · intro hP
    exact Or.inr (Or.inr (Or.inl ⟨s, rfl, hP⟩))

private theorem packH_stage (inR outR : Nat → Nat → Prop) (colR : Nat → Prop)
    (stgR : Nat → Nat → Nat → Prop) (s k x : Nat) :
    hStage (packH inR outR colR stgR) s k x ↔ stgR s k x := by
  constructor
  · rintro (⟨s', x', h, _⟩ | ⟨s', x', h, _⟩ | ⟨s', h, _⟩ | ⟨s', k', x', h, hP⟩)
    · exact absurd (cantorPair_inj h).1 (by decide)
    · exact absurd (cantorPair_inj h).1 (by decide)
    · exact absurd (cantorPair_inj h).1 (by decide)
    · have h1 := (cantorPair_inj h).2
      rcases cantorPair_inj h1 with ⟨rfl, h2⟩
      rcases cantorPair_inj h2 with ⟨rfl, rfl⟩
      exact hP
  · intro hP
    exact Or.inr (Or.inr (Or.inr ⟨s, k, x, rfl, hP⟩))

private def isLeafCode (code : List Nat → Option Bool) (n : Nat) : Prop :=
  ∃ s : List Nat, encodeList s = n ∧ (code s).isSome

private def isColorCode (code : List Nat → Option Bool) (n : Nat) : Prop :=
  ∃ s : List Nat, encodeList s = n ∧ code s = some true

private structure LocalRun (code : List Nat → Option Bool) (s : List Nat) (A : InfSet) where
  outSet : InfSet
  color : Bool
  sub : SubInf outSet A
  homog : IsHomogAt code s outSet color
  inR : Nat → Nat → Prop
  outR : Nat → Nat → Prop
  colR : Nat → Prop
  stgR : Nat → Nat → Nat → Prop
  in_root : ∀ x : Nat, inR (encodeList s) x ↔ InRange A x
  out_root : ∀ x : Nat, outR (encodeList s) x ↔ InRange outSet x
  col_root : colR (encodeList s) ↔ color = true
  valid_sub : ∀ s' : List Nat, IsPrefixList s s' →
    ValidNodeAt (isLeafCode code) (isColorCode code) (packH inR outR colR stgR) (encodeList s')

private theorem validNodeAt_of_equiv {isLeaf isColor : Nat → Prop} {H₁ H₂ : Nat → Prop} {s : Nat}
    (hV : ValidNodeAt isLeaf isColor H₁ s)
    (hInE : ∀ x : Nat, hIn H₁ s x ↔ hIn H₂ s x)
    (hOutE : ∀ x : Nat, hOut H₁ s x ↔ hOut H₂ s x)
    (hColE : hColor H₁ s ↔ hColor H₂ s)
    (hStgE : ∀ k x : Nat, hStage H₁ s k x ↔ hStage H₂ s k x)
    (hChildIn : ∀ a x : Nat, hIn H₁ (cantorPair s a + 1) x ↔ hIn H₂ (cantorPair s a + 1) x)
    (hChildOut : ∀ a x : Nat, hOut H₁ (cantorPair s a + 1) x ↔ hOut H₂ (cantorPair s a + 1) x)
    (hChildCol : ∀ a : Nat, hColor H₁ (cantorPair s a + 1) ↔ hColor H₂ (cantorPair s a + 1)) :
    ValidNodeAt isLeaf isColor H₂ s := by
  have hMinE : ∀ k a : Nat, IsMinPred (hStage H₁ s k) a ↔ IsMinPred (hStage H₂ s k) a := by
    intro k a
    unfold IsMinPred
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hStgE k a).mp h1, fun y hy h => h2 y hy ((hStgE k y).mpr h)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hStgE k a).mpr h1, fun y hy h => h2 y hy ((hStgE k y).mp h)⟩
  constructor
  · intro hL
    rcases hV.1 hL with ⟨hc, ho⟩
    exact ⟨hColE.symm.trans hc, fun x => (hOutE x).symm.trans ((ho x).trans (hInE x))⟩
  · intro hNL
    rcases hV.2 hNL with ⟨hs0, hstep, hcol, hout⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x; exact (hStgE 0 x).symm.trans ((hs0 x).trans (hInE x))
    · intro k a hmin
      rcases hstep k a ((hMinE k a).mpr hmin) with ⟨hi, ho⟩
      refine ⟨?_, ?_⟩
      · intro x
        exact (hChildIn a x).symm.trans ((hi x).trans (and_congr_left (fun _ => hStgE k x)))
      · intro x
        exact (hStgE (k + 1) x).symm.trans ((ho x).trans (hChildOut a x))
    · constructor
      · intro hc m
        rcases hcol.mp (hColE.mpr hc) m with ⟨k, hmk, a, hmin, hca⟩
        exact ⟨k, hmk, a, (hMinE k a).mp hmin, (hChildCol a).mp hca⟩
      · intro hall
        apply hColE.mp
        apply hcol.mpr
        intro m
        rcases hall m with ⟨k, hmk, a, hmin, hca⟩
        exact ⟨k, hmk, a, (hMinE k a).mpr hmin, (hChildCol a).mpr hca⟩
    · intro x
      constructor
      · intro ho
        rcases (hout x).mp ((hOutE x).mpr ho) with ⟨k, hmin, hiff⟩
        exact ⟨k, (hMinE k x).mp hmin, (hChildCol x).symm.trans (hiff.trans hColE)⟩
      · rintro ⟨k, hmin, hiff⟩
        apply (hOutE x).mp
        apply (hout x).mpr
        exact ⟨k, (hMinE k x).mpr hmin, (hChildCol x).trans (hiff.trans hColE.symm)⟩

private theorem validNodeAt_empty {isLeaf isColor : Nat → Prop} {H : Nat → Prop} {s : Nat}
    (hIn : ∀ x : Nat, ¬ hIn H s x)
    (hOut : ∀ x : Nat, ¬ hOut H s x)
    (hStg : ∀ k x : Nat, ¬ hStage H s k x)
    (hColL : isLeaf s → (hColor H s ↔ isColor s))
    (hColNL : ¬ isLeaf s → ¬ hColor H s) :
    ValidNodeAt isLeaf isColor H s := by
  constructor
  · intro hL
    exact ⟨hColL hL, fun x => ⟨fun h => False.elim (hOut x h), fun h => False.elim (hIn x h)⟩⟩
  · intro hNL
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x; exact ⟨fun h => False.elim (hStg 0 x h), fun h => False.elim (hIn x h)⟩
    · intro k a hmin; exact False.elim (hStg k a hmin.1)
    · constructor
      · intro hc; exact False.elim (hColNL hNL hc)
      · intro hall; rcases hall 0 with ⟨k, _, a, hmin, _⟩; exact False.elim (hStg k a hmin.1)
    · intro x
      constructor
      · intro ho; exact False.elim (hOut x ho)
      · rintro ⟨k, hmin, _⟩; exact False.elim (hStg k x hmin.1)

private theorem clopen_ramsey_local {code : List Nat → Option Bool} {s : List Nat}
    (ht : ClopenAt code s) :
    ∀ (A : InfSet), AboveAll s A → Nonempty (LocalRun code s A) := by
  induction ht with
  | leaf s c h =>
    intro A _
    let inR : Nat → Nat → Prop := fun s' x => s' = encodeList s ∧ InRange A x
    let outR : Nat → Nat → Prop := fun s' x => s' = encodeList s ∧ InRange A x
    let colR : Nat → Prop := fun s' => isColorCode code s'
    let stgR : Nat → Nat → Nat → Prop := fun _ _ _ => False
    refine ⟨⟨A, c, subInf_refl A, ?_, inR, outR, colR, stgR, ?_, ?_, ?_, ?_⟩⟩
    · intro C _
      refine ⟨0, ?_, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      simpa [prefixInf] using h
    · intro x; simp [inR]
    · intro x; simp [outR]
    · constructor
      · rintro ⟨t, ht, hct⟩
        have hts : t = s := encodeList_inj ht
        subst hts
        rw [h] at hct
        exact Option.some.inj hct
      · intro hc
        exact ⟨s, rfl, hc ▸ h⟩
    · intro s' hs'
      by_cases heq : s' = s
      · subst s'
        constructor
        · intro _
          refine ⟨?_, ?_⟩
          · rw [packH_color]
          · intro x
            rw [packH_out, packH_in]
        · intro hNL
          exact False.elim (hNL ⟨s, rfl, by rw [h]; rfl⟩)
      · have hne : encodeList s' ≠ encodeList s := fun h' => heq (encodeList_inj h')
        apply validNodeAt_empty
        · intro x; rw [packH_in]; rintro ⟨h1, _⟩; exact hne h1
        · intro x; rw [packH_out]; rintro ⟨h1, _⟩; exact hne h1
        · intro k x; rw [packH_stage]; exact id
        · intro _; rw [packH_color]
        · intro hNL; rw [packH_color]
          rintro ⟨t, ht, hct⟩
          exact hNL ⟨t, ht, by rw [hct]; rfl⟩
  | branch s h child ih =>
    intro A hA
    -- Extract a uniform step function from IH using Classical.choice
    let stepFn : ∀ (n : Nat), AboveList s n →
        ∀ (A' : InfSet), AboveAll (s ++ [n]) A' → LocalRun code (s ++ [n]) A' :=
      fun n hn A' hA' => Classical.choice (ih n hn A' hA')
    -- Build the omega-sequence of thinned sets and local runs
    let State := { A' : InfSet // SubInf A' A ∧ AboveAll s A' }
    let nextState : State → State := fun st =>
      let A' := st.1
      let a := A'.val 0
      have ha : AboveList s a := st.2.2 a ⟨0, rfl⟩
      have hTailAb : AboveAll (s ++ [a]) (tailInf A') := by
        intro x hx
        rcases (inRange_tailInf A' x).mp hx with ⟨hxA', hax⟩
        exact aboveList_snoc (st.2.2 x hxA') hax
      let res := stepFn a ha (tailInf A') hTailAb
      ⟨res.outSet, subInf_trans res.sub (subInf_trans (subInf_tailInf A') st.2.1),
        fun x hx => st.2.2 x (subInf_tailInf A' x (res.sub x hx))⟩
    let seq : Nat → State := Nat.rec ⟨A, subInf_refl A, hA⟩ (fun _ st => nextState st)
    let aSeq : Nat → Nat := fun k => (seq k).1.val 0
    have haAb : ∀ k : Nat, AboveList s (aSeq k) := fun k => (seq k).2.2 (aSeq k) ⟨0, rfl⟩
    have hTailAb : ∀ k : Nat, AboveAll (s ++ [aSeq k]) (tailInf (seq k).1) := by
      intro k x hx
      rcases (inRange_tailInf (seq k).1 x).mp hx with ⟨hxA', hax⟩
      exact aboveList_snoc ((seq k).2.2 x hxA') hax
    let runAt : ∀ k : Nat, LocalRun code (s ++ [aSeq k]) (tailInf (seq k).1) :=
      fun k => stepFn (aSeq k) (haAb k) (tailInf (seq k).1) (hTailAb k)
    have hSeqSucc : ∀ k : Nat, (seq (k + 1)).1 = (runAt k).outSet := fun _ => rfl
    have ha_step_lt : ∀ k : Nat, aSeq k < aSeq (k + 1) := by
      intro k
      have hmem : InRange (seq (k + 1)).1 (aSeq (k + 1)) := ⟨0, rfl⟩
      rw [hSeqSucc k] at hmem
      have htail : InRange (tailInf (seq k).1) (aSeq (k + 1)) := (runAt k).sub _ hmem
      exact ((inRange_tailInf (seq k).1 _).mp htail).2
    have ha_strictMono : ∀ i j : Nat, i < j → aSeq i < aSeq j := by
      intro i j hij
      induction hij with
      | refl => exact ha_step_lt i
      | step _ ih' => exact Nat.lt_trans ih' (ha_step_lt _)
    have ha_inj : ∀ {i j : Nat}, aSeq i = aSeq j → i = j := by
      intro i j hij
      cases Nat.lt_trichotomy i j with
      | inl hlt => exact False.elim (Nat.ne_of_lt (ha_strictMono i j hlt) hij)
      | inr hge =>
        cases hge with
        | inl heq => exact heq
        | inr hgt => exact False.elim (Nat.ne_of_gt (ha_strictMono j i hgt) hij)
    have ha_le : ∀ k : Nat, k ≤ aSeq k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ihk => exact Nat.lt_of_le_of_lt ihk (ha_step_lt k)
    have hSeqSub : ∀ {i j : Nat}, i ≤ j → SubInf (seq j).1 (seq i).1 := by
      intro i j hij
      induction hij with
      | refl => exact subInf_refl _
      | step _ ih' =>
        intro x hx
        rw [hSeqSucc _] at hx
        exact ih' x (subInf_tailInf _ x ((runAt _).sub x hx))
    -- Pigeonhole on colors
    let cSeq : Nat → Bool := fun k => (runAt k).color
    let infTrue : Prop := ∀ m : Nat, ∃ k : Nat, m ≤ k ∧ cSeq k = true
    let cStar : Bool := @ite _ infTrue (Classical.propDecidable _) true false
    have hcStar_iff : cStar = true ↔ infTrue := by
      dsimp only [cStar]
      by_cases hT : infTrue
      · rw [if_pos hT]; exact ⟨fun _ => hT, fun _ => rfl⟩
      · rw [if_neg hT]; exact ⟨(fun h => by cases h), (fun h => False.elim (hT h))⟩
    have hInfCStar : ∀ m : Nat, ∃ k : Nat, m ≤ k ∧ cSeq k = cStar := by
      intro m
      by_cases hT : infTrue
      · rcases hT m with ⟨k, hmk, hk⟩
        exact ⟨k, hmk, hk.trans (hcStar_iff.mpr hT).symm⟩
      · have hnot : ∃ m₀ : Nat, ∀ k : Nat, m₀ ≤ k → cSeq k ≠ true := by
          apply Classical.byContradiction; intro hall
          apply hT
          intro m₀
          apply Classical.byContradiction; intro hnone
          apply hall
          exact ⟨m₀, fun k hmk hk => hnone ⟨k, hmk, hk⟩⟩
        rcases hnot with ⟨m₀, hm₀⟩
        refine ⟨Nat.max m m₀, Nat.le_max_left m m₀, ?_⟩
        have hne : cSeq (Nat.max m m₀) ≠ true := hm₀ _ (Nat.le_max_right m m₀)
        have hcf : cStar = false := by
          cases hc : cStar with
          | false => rfl
          | true => exact False.elim (hT (hcStar_iff.mp hc))
        cases hck : cSeq (Nat.max m m₀) with
        | false => exact hcf.symm
        | true => exact False.elim (hne hck)
    -- Build homogeneous output set B
    let BPred : Nat → Prop := fun x => ∃ k : Nat, aSeq k = x ∧ cSeq k = cStar
    have hBPredInf : ∀ m : Nat, ∃ x : Nat, m ≤ x ∧ BPred x := by
      intro m
      rcases hInfCStar m with ⟨k, hmk, hck⟩
      exact ⟨aSeq k, Nat.le_trans hmk (ha_le k), k, rfl, hck⟩
    let B : InfSet := infSetOfPred BPred hBPredInf
    have hBSub : SubInf B A := by
      intro x hx
      rcases (inRange_infSetOfPred BPred hBPredInf x).mp hx with ⟨k, rfl, _⟩
      exact (seq k).2.1 (aSeq k) ⟨0, rfl⟩
    have hBHom : IsHomogAt code s B cStar := by
      intro C hCB
      have h0B : InRange B (C.val 0) := hCB (C.val 0) ⟨0, rfl⟩
      rcases (inRange_infSetOfPred BPred hBPredInf (C.val 0)).mp h0B with ⟨k, hak, hck⟩
      have hTailSub : SubInf (tailInf C) (runAt k).outSet := by
        intro y hy
        rcases (inRange_tailInf C y).mp hy with ⟨hyC, h0y⟩
        have hyB : InRange B y := hCB y hyC
        rcases (inRange_infSetOfPred BPred hBPredInf y).mp hyB with ⟨j, rfl, _⟩
        have hlt : aSeq k < aSeq j := hak ▸ h0y
        have hkj : k < j := by
          cases Nat.lt_trichotomy k j with
          | inl h' => exact h'
          | inr hge =>
            cases hge with
            | inl heq => subst heq; exact False.elim (Nat.lt_irrefl _ hlt)
            | inr hgt => exact False.elim (Nat.lt_asymm hlt (ha_strictMono j k hgt))
        have hmem : InRange (seq j).1 (aSeq j) := ⟨0, rfl⟩
        exact hSeqSub hkj (aSeq j) hmem
      rcases (runAt k).homog (tailInf C) hTailSub with ⟨m, hm, hnone⟩
      have hpre_eq : ∀ r : Nat, s ++ prefixInf C (r + 1) = (s ++ [aSeq k]) ++ prefixInf (tailInf C) r := by
        intro r
        induction r with
        | zero => simp [prefixInf, hak]
        | succ r ihr =>
          change s ++ (prefixInf C (r + 1) ++ [C.val (r + 1)]) =
            (s ++ [aSeq k]) ++ (prefixInf (tailInf C) r ++ [(tailInf C).val r])
          rw [← List.append_assoc, ihr, ← List.append_assoc]
          rfl
      refine ⟨m + 1, ?_, ?_⟩
      · rw [hpre_eq m, ← hck]; exact hm
      · intro j hj
        cases j with
        | zero => simpa [prefixInf] using h
        | succ r =>
          rw [hpre_eq r]
          exact hnone r (Nat.lt_of_succ_lt_succ hj)
    -- Assemble combined witness table H
    let inR : Nat → Nat → Prop := fun n x =>
      (n = encodeList s ∧ InRange A x) ∨
      ∃ k : Nat, ∃ s' : List Nat, encodeList s' = n ∧ IsPrefixList (s ++ [aSeq k]) s' ∧
        (runAt k).inR n x
    let outR : Nat → Nat → Prop := fun n x =>
      (n = encodeList s ∧ InRange B x) ∨
      ∃ k : Nat, ∃ s' : List Nat, encodeList s' = n ∧ IsPrefixList (s ++ [aSeq k]) s' ∧
        (runAt k).outR n x
    let colR : Nat → Prop := fun n =>
      (n = encodeList s ∧ cStar = true) ∨
      (∃ k : Nat, ∃ s' : List Nat, encodeList s' = n ∧ IsPrefixList (s ++ [aSeq k]) s' ∧
        (runAt k).colR n) ∨
      (n ≠ encodeList s ∧
        (∀ k : Nat, ∀ s' : List Nat, encodeList s' = n → ¬ IsPrefixList (s ++ [aSeq k]) s') ∧
        isColorCode code n)
    let stgR : Nat → Nat → Nat → Prop := fun n k x =>
      (n = encodeList s ∧ InRange (seq k).1 x) ∨
      ∃ j : Nat, ∃ s' : List Nat, encodeList s' = n ∧ IsPrefixList (s ++ [aSeq j]) s' ∧
        (runAt j).stgR n k x
    let H := packH inR outR colR stgR
    -- Helper: at s itself, no child prefix applies
    have hInS : ∀ x : Nat, inR (encodeList s) x ↔ InRange A x := by
      intro x
      constructor
      · rintro (⟨_, hA'⟩ | ⟨k, s', hs', hp, _⟩)
        · exact hA'
        · have heq := encodeList_inj hs'; subst s'
          exact False.elim (isPrefixList_not_self_snoc s (aSeq k) hp)
      · intro hA'; exact Or.inl ⟨rfl, hA'⟩
    have hOutS : ∀ x : Nat, outR (encodeList s) x ↔ InRange B x := by
      intro x
      constructor
      · rintro (⟨_, hB'⟩ | ⟨k, s', hs', hp, _⟩)
        · exact hB'
        · have heq := encodeList_inj hs'; subst s'
          exact False.elim (isPrefixList_not_self_snoc s (aSeq k) hp)
      · intro hB'; exact Or.inl ⟨rfl, hB'⟩
    have hColS : colR (encodeList s) ↔ cStar = true := by
      constructor
      · rintro (⟨_, hc⟩ | ⟨k, s', hs', hp, _⟩ | ⟨hne, _, _⟩)
        · exact hc
        · have heq := encodeList_inj hs'; subst s'
          exact False.elim (isPrefixList_not_self_snoc s (aSeq k) hp)
        · exact False.elim (hne rfl)
      · intro hc; exact Or.inl ⟨rfl, hc⟩
    have hStgS : ∀ k x : Nat, stgR (encodeList s) k x ↔ InRange (seq k).1 x := by
      intro k x
      constructor
      · rintro (⟨_, hS'⟩ | ⟨j, s', hs', hp, _⟩)
        · exact hS'
        · have heq := encodeList_inj hs'; subst s'
          exact False.elim (isPrefixList_not_self_snoc s (aSeq j) hp)
      · intro hS'; exact Or.inl ⟨rfl, hS'⟩
    -- Helper: at any s' with prefix s ++ [aSeq k], H agrees with runAt k
    have hInChild : ∀ (k : Nat) (s' : List Nat), IsPrefixList (s ++ [aSeq k]) s' →
        ∀ x : Nat, inR (encodeList s') x ↔ (runAt k).inR (encodeList s') x := by
      intro k s' hp x
      constructor
      · rintro (⟨heq, _⟩ | ⟨j, t, ht, hpj, hP⟩)
        · have hss := encodeList_inj heq; subst s'
          exact False.elim (isPrefixList_not_self_snoc s (aSeq k) hp)
        · have hts := encodeList_inj ht; subst t
          have haj := isPrefixList_snoc_inj hp hpj
          have hkj := ha_inj haj
          subst hkj
          exact hP
      · intro hP
        exact Or.inr ⟨k, s', rfl, hp, hP⟩
    have hOutChild : ∀ (k : Nat) (s' : List Nat), IsPrefixList (s ++ [aSeq k]) s' →
        ∀ x : Nat, outR (encodeList s') x ↔ (runAt k).outR (encodeList s') x := by
      intro k s' hp x
      constructor
      · rintro (⟨heq, _⟩ | ⟨j, t, ht, hpj, hP⟩)
        · have hss := encodeList_inj heq; subst s'
          exact False.elim (isPrefixList_not_self_snoc s (aSeq k) hp)
        · have hts := encodeList_inj ht; subst t
          have haj := isPrefixList_snoc_inj hp hpj
          have hkj := ha_inj haj
          subst hkj
          exact hP
      · intro hP
        exact Or.inr ⟨k, s', rfl, hp, hP⟩
    have hColChild : ∀ (k : Nat) (s' : List Nat), IsPrefixList (s ++ [aSeq k]) s' →
        (colR (encodeList s') ↔ (runAt k).colR (encodeList s')) := by
      intro k s' hp
      constructor
      · rintro (⟨heq, _⟩ | ⟨j, t, ht, hpj, hP⟩ | ⟨_, hno, _⟩)
        · have hss := encodeList_inj heq; subst s'
          exact False.elim (isPrefixList_not_self_snoc s (aSeq k) hp)
        · have hts := encodeList_inj ht; subst t
          have haj := isPrefixList_snoc_inj hp hpj
          have hkj := ha_inj haj
          subst hkj
          exact hP
        · exact False.elim (hno k s' rfl hp)
      · intro hP
        exact Or.inr (Or.inl ⟨k, s', rfl, hp, hP⟩)
    have hStgChild : ∀ (k : Nat) (s' : List Nat), IsPrefixList (s ++ [aSeq k]) s' →
        ∀ m x : Nat, stgR (encodeList s') m x ↔ (runAt k).stgR (encodeList s') m x := by
      intro k s' hp m x
      constructor
      · rintro (⟨heq, _⟩ | ⟨j, t, ht, hpj, hP⟩)
        · have hss := encodeList_inj heq; subst s'
          exact False.elim (isPrefixList_not_self_snoc s (aSeq k) hp)
        · have hts := encodeList_inj ht; subst t
          have haj := isPrefixList_snoc_inj hp hpj
          have hkj := ha_inj haj
          subst hkj
          exact hP
      · intro hP
        exact Or.inr ⟨k, s', rfl, hp, hP⟩
    refine ⟨⟨B, cStar, hBSub, hBHom, inR, outR, colR, stgR, hInS, hOutS, hColS, ?_⟩⟩
    intro s' hs'
    by_cases heq : s' = s
    · subst s'
      constructor
      · intro hL
        rcases hL with ⟨t, ht, hsome⟩
        have hts := encodeList_inj ht; subst t
        rw [h] at hsome; cases hsome
      · intro _
        have hMinStage : ∀ k a : Nat, IsMinPred (hStage H (encodeList s) k) a ↔ a = aSeq k := by
          intro k a
          constructor
          · intro hmin
            have hmin' : IsMinPred (InRange (seq k).1) a :=
              ⟨(hStgS k a).mp ((packH_stage ..).mp hmin.1),
               fun y hy h => hmin.2 y hy ((packH_stage ..).mpr ((hStgS k y).mpr h))⟩
            exact isMinPred_unique hmin' (infSet_min (seq k).1)
          · rintro rfl
            have hmin' := infSet_min (seq k).1
            exact ⟨(packH_stage ..).mpr ((hStgS k _).mpr hmin'.1),
                   fun y hy h => hmin'.2 y hy ((hStgS k y).mp ((packH_stage ..).mp h))⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x
          rw [packH_stage, packH_in, hStgS, hInS]; rfl
        · intro k a hmin
          have ha : a = aSeq k := (hMinStage k a).mp hmin
          subst ha
          have hcode : cantorPair (encodeList s) (aSeq k) + 1 = encodeList (s ++ [aSeq k]) :=
            (encodeList_snoc s (aSeq k)).symm
          rw [hcode]
          refine ⟨?_, ?_⟩
          · intro x
            rw [packH_in, packH_stage, hInChild k (s ++ [aSeq k]) (isPrefixList_refl _),
              (runAt k).in_root x, hStgS, inRange_tailInf]
          · intro x
            rw [packH_stage, packH_out, hStgS (k + 1) x,
              hOutChild k (s ++ [aSeq k]) (isPrefixList_refl _) x,
              (runAt k).out_root x, hSeqSucc k]
        · rw [packH_color, hColS, hcStar_iff]
          constructor
          · intro hT m
            rcases hT m with ⟨k, hmk, hck⟩
            refine ⟨k, hmk, aSeq k, (hMinStage k (aSeq k)).mpr rfl, ?_⟩
            rw [← encodeList_snoc, packH_color, hColChild k (s ++ [aSeq k]) (isPrefixList_refl _),
              (runAt k).col_root]
            exact hck
          · intro hall m
            rcases hall m with ⟨k, hmk, a, hmin, hca⟩
            have ha := (hMinStage k a).mp hmin; subst ha
            rw [← encodeList_snoc, packH_color, hColChild k (s ++ [aSeq k]) (isPrefixList_refl _),
              (runAt k).col_root] at hca
            exact ⟨k, hmk, hca⟩
        · intro x
          rw [packH_out, hOutS, inRange_infSetOfPred]
          constructor
          · rintro ⟨k, rfl, hck⟩
            refine ⟨k, (hMinStage k (aSeq k)).mpr rfl, ?_⟩
            rw [← encodeList_snoc, packH_color, packH_color, hColS,
              hColChild k (s ++ [aSeq k]) (isPrefixList_refl _), (runAt k).col_root]
            constructor
            · intro h1; exact hck.symm.trans h1
            · intro h1; exact hck.trans h1
          · rintro ⟨k, hmin, hiff⟩
            have hx := (hMinStage k x).mp hmin; subst hx
            rw [← encodeList_snoc, packH_color, packH_color, hColS,
              hColChild k (s ++ [aSeq k]) (isPrefixList_refl _), (runAt k).col_root] at hiff
            refine ⟨k, rfl, ?_⟩
            change cSeq k = true ↔ cStar = true at hiff
            cases hc1 : cSeq k <;> cases hc2 : cStar
            · rfl
            · exact False.elim (by have := hiff.mpr hc2; rw [hc1] at this; cases this)
            · exact False.elim (by have := hiff.mp hc1; rw [hc2] at this; cases this)
            · rfl
    · by_cases hchild : ∃ k : Nat, IsPrefixList (s ++ [aSeq k]) s'
      · rcases hchild with ⟨k, hp⟩
        apply validNodeAt_of_equiv ((runAt k).valid_sub s' hp)
        · intro x; rw [packH_in, packH_in]; exact (hInChild k s' hp x).symm
        · intro x; rw [packH_out, packH_out]; exact (hOutChild k s' hp x).symm
        · rw [packH_color, packH_color]; exact (hColChild k s' hp).symm
        · intro m x; rw [packH_stage, packH_stage]; exact (hStgChild k s' hp m x).symm
        · intro a x
          have hcode : cantorPair (encodeList s') a + 1 = encodeList (s' ++ [a]) :=
            (encodeList_snoc s' a).symm
          have hp' : IsPrefixList (s ++ [aSeq k]) (s' ++ [a]) :=
            isPrefixList_trans hp ⟨[a], rfl⟩
          rw [hcode, packH_in, packH_in]
          exact (hInChild k (s' ++ [a]) hp' x).symm
        · intro a x
          have hcode : cantorPair (encodeList s') a + 1 = encodeList (s' ++ [a]) :=
            (encodeList_snoc s' a).symm
          have hp' : IsPrefixList (s ++ [aSeq k]) (s' ++ [a]) :=
            isPrefixList_trans hp ⟨[a], rfl⟩
          rw [hcode, packH_out, packH_out]
          exact (hOutChild k (s' ++ [a]) hp' x).symm
        · intro a
          have hcode : cantorPair (encodeList s') a + 1 = encodeList (s' ++ [a]) :=
            (encodeList_snoc s' a).symm
          have hp' : IsPrefixList (s ++ [aSeq k]) (s' ++ [a]) :=
            isPrefixList_trans hp ⟨[a], rfl⟩
          rw [hcode, packH_color, packH_color]
          exact (hColChild k (s' ++ [a]) hp').symm
      · have hne : encodeList s' ≠ encodeList s := fun h' => heq (encodeList_inj h')
        have hno : ∀ k : Nat, ∀ t : List Nat, encodeList t = encodeList s' →
            ¬ IsPrefixList (s ++ [aSeq k]) t := by
          intro k t ht hp
          have hts := encodeList_inj ht; subst t
          exact hchild ⟨k, hp⟩
        apply validNodeAt_empty
        · intro x; rw [packH_in]
          rintro (⟨h1, _⟩ | ⟨k, t, ht, hp, _⟩)
          · exact hne h1
          · exact hno k t ht hp
        · intro x; rw [packH_out]
          rintro (⟨h1, _⟩ | ⟨k, t, ht, hp, _⟩)
          · exact hne h1
          · exact hno k t ht hp
        · intro m x; rw [packH_stage]
          rintro (⟨h1, _⟩ | ⟨k, t, ht, hp, _⟩)
          · exact hne h1
          · exact hno k t ht hp
        · intro _
          rw [packH_color]
          constructor
          · rintro (⟨h1, _⟩ | ⟨k, t, ht, hp, _⟩ | ⟨_, _, hc⟩)
            · exact False.elim (hne h1)
            · exact False.elim (hno k t ht hp)
            · exact hc
          · intro hc
            exact Or.inr (Or.inr ⟨hne, hno, hc⟩)
        · intro hNL
          rw [packH_color]
          rintro (⟨h1, _⟩ | ⟨k, t, ht, hp, _⟩ | ⟨_, _, hc⟩)
          · exact hne h1
          · exact hno k t ht hp
          · rcases hc with ⟨t, ht, hct⟩
            exact hNL ⟨t, ht, by rw [hct]; rfl⟩

/-- Part 1: Galvin-Prikry / Nash-Williams Clopen Ramsey Theorem. -/
private theorem part1_clopen_ramsey (code : List Nat → Option Bool) (ht : ClopenAt code [])
    (A : InfSet) : ∃ (B : InfSet) (c : Bool), SubInf B A ∧ IsHomogeneous code B c := by
  have hAb : AboveAll [] A := fun _ _ _ h => by cases h
  rcases clopen_ramsey_local ht A hAb with ⟨res⟩
  refine ⟨res.outSet, res.color, res.sub, ?_⟩
  intro C hCB
  rcases res.homog C hCB with ⟨k, hk, hnone⟩
  exact ⟨k, hk, hnone⟩

/-- Uniqueness of `ValidRunArith` along a well-founded clopen tree. -/
private theorem validRun_unique_aux {isLeaf isColor : Nat → Prop}
    {code : List Nat → Option Bool}
    (hMatchLeaf : ∀ s : List Nat, isLeaf (encodeList s) ↔ (code s).isSome)
    {H₁ H₂ : Nat → Prop}
    (hV₁ : ValidRunArith isLeaf isColor H₁) (hV₂ : ValidRunArith isLeaf isColor H₂)
    {s : List Nat} (ht : ClopenAt code s) :
    (∀ m : Nat, ∃ x : Nat, m ≤ x ∧ hIn H₁ (encodeList s) x) →
    (∀ x : Nat, hIn H₁ (encodeList s) x → AboveList s x) →
    (∀ x : Nat, hIn H₁ (encodeList s) x ↔ hIn H₂ (encodeList s) x) →
    (hColor H₁ (encodeList s) ↔ hColor H₂ (encodeList s)) ∧
    (∀ x : Nat, hOut H₁ (encodeList s) x ↔ hOut H₂ (encodeList s) x) ∧
    (∀ m : Nat, ∃ x : Nat, m ≤ x ∧ hOut H₁ (encodeList s) x) ∧
    (∀ x : Nat, hOut H₁ (encodeList s) x → AboveList s x) := by
  induction ht with
  | leaf s c h =>
    intro hInf hAb hInEq
    have hL : isLeaf (encodeList s) := (hMatchLeaf s).mpr (by rw [h]; rfl)
    rcases (hV₁.2 (encodeList s)).1 hL with ⟨hc₁, ho₁⟩
    rcases (hV₂.2 (encodeList s)).1 hL with ⟨hc₂, ho₂⟩
    refine ⟨hc₁.trans hc₂.symm, ?_, ?_, ?_⟩
    · intro x; exact (ho₁ x).trans ((hInEq x).trans (ho₂ x).symm)
    · intro m; rcases hInf m with ⟨x, hmx, hx⟩; exact ⟨x, hmx, (ho₁ x).mpr hx⟩
    · intro x hx; exact hAb x ((ho₁ x).mp hx)
  | branch s h child ih =>
    intro hInf hAb hInEq
    have hNL : ¬ isLeaf (encodeList s) := fun hL => by
      have hsome := (hMatchLeaf s).mp hL
      rw [h] at hsome; cases hsome
    rcases (hV₁.2 (encodeList s)).2 hNL with ⟨hs0₁, hstep₁, hcol₁, hout₁⟩
    rcases (hV₂.2 (encodeList s)).2 hNL with ⟨hs0₂, hstep₂, hcol₂, hout₂⟩
    -- Prove by induction on k that Stage(s, k) is infinite above s and equal in H₁, H₂
    have hStageInd : ∀ k : Nat,
        (∀ m : Nat, ∃ x : Nat, m ≤ x ∧ hStage H₁ (encodeList s) k x) ∧
        (∀ x : Nat, hStage H₁ (encodeList s) k x → AboveList s x) ∧
        (∀ x : Nat, hStage H₁ (encodeList s) k x ↔ hStage H₂ (encodeList s) k x) := by
      intro k
      induction k with
      | zero =>
        refine ⟨?_, ?_, ?_⟩
        · intro m; rcases hInf m with ⟨x, hmx, hx⟩; exact ⟨x, hmx, (hs0₁ x).mpr hx⟩
        · intro x hx; exact hAb x ((hs0₁ x).mp hx)
        · intro x; exact (hs0₁ x).trans ((hInEq x).trans (hs0₂ x).symm)
      | succ k ihk =>
        rcases ihk with ⟨hkInf, hkAb, hkEq⟩
        rcases hkInf 0 with ⟨x₀, _, hx₀⟩
        rcases exists_least (hStage H₁ (encodeList s) k) ⟨x₀, hx₀⟩ with ⟨a, ha₁, hmin₁⟩
        have hMin₁ : IsMinPred (hStage H₁ (encodeList s) k) a := ⟨ha₁, hmin₁⟩
        have hMin₂ : IsMinPred (hStage H₂ (encodeList s) k) a :=
          ⟨(hkEq a).mp ha₁, fun y hy h => hmin₁ y hy ((hkEq y).mpr h)⟩
        rcases hstep₁ k a hMin₁ with ⟨hInC₁, hStgN₁⟩
        rcases hstep₂ k a hMin₂ with ⟨hInC₂, hStgN₂⟩
        have hcode : cantorPair (encodeList s) a + 1 = encodeList (s ++ [a]) :=
          (encodeList_snoc s a).symm
        rw [hcode] at hInC₁ hStgN₁ hInC₂ hStgN₂
        have haAb : AboveList s a := hkAb a ha₁
        have hChildInf : ∀ m : Nat, ∃ x : Nat, m ≤ x ∧ hIn H₁ (encodeList (s ++ [a])) x := by
          intro m
          rcases hkInf (Nat.max m (a + 1)) with ⟨x, hmx, hx⟩
          exact ⟨x, Nat.le_trans (Nat.le_max_left _ _) hmx,
            (hInC₁ x).mpr ⟨hx, Nat.lt_of_lt_of_le (Nat.lt_succ_self a)
              (Nat.le_trans (Nat.le_max_right _ _) hmx)⟩⟩
        have hChildAb : ∀ x : Nat, hIn H₁ (encodeList (s ++ [a])) x → AboveList (s ++ [a]) x := by
          intro x hx
          rcases (hInC₁ x).mp hx with ⟨hxk, hax⟩
          exact aboveList_snoc (hkAb x hxk) hax
        have hChildInEq : ∀ x : Nat, hIn H₁ (encodeList (s ++ [a])) x ↔
            hIn H₂ (encodeList (s ++ [a])) x := by
          intro x
          exact (hInC₁ x).trans ((and_congr_left (fun _ => hkEq x)).trans (hInC₂ x).symm)
        rcases ih a haAb hChildInf hChildAb hChildInEq with ⟨_, hOutCEq, hOutCInf, hOutCAb⟩
        refine ⟨?_, ?_, ?_⟩
        · intro m
          rcases hOutCInf m with ⟨x, hmx, hx⟩
          exact ⟨x, hmx, (hStgN₁ x).mpr hx⟩
        · intro x hx
          have h1 := hOutCAb x ((hStgN₁ x).mp hx)
          intro y hy
          exact h1 y (List.mem_append_left [a] hy)
        · intro x
          exact (hStgN₁ x).trans ((hOutCEq x).trans (hStgN₂ x).symm)
    -- For every k, the unique minimum a_k agrees and child colors agree
    have hMinEx : ∀ k : Nat, ∃ a : Nat,
        IsMinPred (hStage H₁ (encodeList s) k) a ∧
        IsMinPred (hStage H₂ (encodeList s) k) a ∧
        (hColor H₁ (cantorPair (encodeList s) a + 1) ↔
         hColor H₂ (cantorPair (encodeList s) a + 1)) ∧
        AboveList s a := by
      intro k
      rcases hStageInd k with ⟨hkInf, hkAb, hkEq⟩
      rcases hkInf 0 with ⟨x₀, _, hx₀⟩
      rcases exists_least (hStage H₁ (encodeList s) k) ⟨x₀, hx₀⟩ with ⟨a, ha₁, hmin₁⟩
      have hMin₁ : IsMinPred (hStage H₁ (encodeList s) k) a := ⟨ha₁, hmin₁⟩
      have hMin₂ : IsMinPred (hStage H₂ (encodeList s) k) a :=
        ⟨(hkEq a).mp ha₁, fun y hy h => hmin₁ y hy ((hkEq y).mpr h)⟩
      rcases hstep₁ k a hMin₁ with ⟨hInC₁, _⟩
      rcases hstep₂ k a hMin₂ with ⟨hInC₂, _⟩
      have hcode : cantorPair (encodeList s) a + 1 = encodeList (s ++ [a]) :=
        (encodeList_snoc s a).symm
      rw [hcode] at hInC₁ hInC₂
      have haAb : AboveList s a := hkAb a ha₁
      have hChildInf : ∀ m : Nat, ∃ x : Nat, m ≤ x ∧ hIn H₁ (encodeList (s ++ [a])) x := by
        intro m
        rcases hkInf (Nat.max m (a + 1)) with ⟨x, hmx, hx⟩
        exact ⟨x, Nat.le_trans (Nat.le_max_left _ _) hmx,
          (hInC₁ x).mpr ⟨hx, Nat.lt_of_lt_of_le (Nat.lt_succ_self a)
            (Nat.le_trans (Nat.le_max_right _ _) hmx)⟩⟩
      have hChildAb : ∀ x : Nat, hIn H₁ (encodeList (s ++ [a])) x → AboveList (s ++ [a]) x := by
        intro x hx
        rcases (hInC₁ x).mp hx with ⟨hxk, hax⟩
        exact aboveList_snoc (hkAb x hxk) hax
      have hChildInEq : ∀ x : Nat, hIn H₁ (encodeList (s ++ [a])) x ↔
          hIn H₂ (encodeList (s ++ [a])) x := by
        intro x
        exact (hInC₁ x).trans ((and_congr_left (fun _ => hkEq x)).trans (hInC₂ x).symm)
      rcases ih a haAb hChildInf hChildAb hChildInEq with ⟨hColCEq, _, _, _⟩
      exact ⟨a, hMin₁, hMin₂, hcode ▸ hColCEq, haAb⟩
    -- Prove minima are strictly increasing in k so k <= a_k
    have hMinMono : ∀ k a b : Nat,
        IsMinPred (hStage H₁ (encodeList s) k) a →
        IsMinPred (hStage H₁ (encodeList s) (k + 1)) b → a < b := by
      intro k a b hma hmb
      rcases hstep₁ k a hma with ⟨hInC₁, hStgN₁⟩
      have hcode : cantorPair (encodeList s) a + 1 = encodeList (s ++ [a]) :=
        (encodeList_snoc s a).symm
      rw [hcode] at hInC₁ hStgN₁
      rcases hStageInd k with ⟨hkInf, hkAb, hkEq⟩
      have haAb : AboveList s a := hkAb a hma.1
      have hChildInf : ∀ m : Nat, ∃ x : Nat, m ≤ x ∧ hIn H₁ (encodeList (s ++ [a])) x := by
        intro m
        rcases hkInf (Nat.max m (a + 1)) with ⟨x, hmx, hx⟩
        exact ⟨x, Nat.le_trans (Nat.le_max_left _ _) hmx,
          (hInC₁ x).mpr ⟨hx, Nat.lt_of_lt_of_le (Nat.lt_succ_self a)
            (Nat.le_trans (Nat.le_max_right _ _) hmx)⟩⟩
      have hChildAb : ∀ x : Nat, hIn H₁ (encodeList (s ++ [a])) x → AboveList (s ++ [a]) x := by
        intro x hx
        rcases (hInC₁ x).mp hx with ⟨hxk, hax⟩
        exact aboveList_snoc (hkAb x hxk) hax
      have hChildInEq : ∀ x : Nat, hIn H₁ (encodeList (s ++ [a])) x ↔
          hIn H₂ (encodeList (s ++ [a])) x := by
        intro x
        rcases hstep₂ k a ⟨(hkEq a).mp hma.1, fun y hy h => hma.2 y hy ((hkEq y).mpr h)⟩ with ⟨hInC₂, _⟩
        rw [hcode] at hInC₂
        exact (hInC₁ x).trans ((and_congr_left (fun _ => hkEq x)).trans (hInC₂ x).symm)
      rcases ih a haAb hChildInf hChildAb hChildInEq with ⟨_, _, _, hOutCAb⟩
      have hbOut : hOut H₁ (encodeList (s ++ [a])) b := (hStgN₁ b).mp hmb.1
      exact hOutCAb b hbOut a (by simp)
    have hMinGeK : ∀ k a : Nat, IsMinPred (hStage H₁ (encodeList s) k) a → k ≤ a := by
      intro k
      induction k with
      | zero => intro _ _; exact Nat.zero_le _
      | succ k ihk =>
        intro b hmb
        rcases hMinEx k with ⟨a, hma, _, _, _⟩
        exact Nat.lt_of_le_of_lt (ihk a hma) (hMinMono k a b hma hmb)
    -- Color agreement
    have hColEq : hColor H₁ (encodeList s) ↔ hColor H₂ (encodeList s) := by
      rw [hcol₁, hcol₂]
      constructor
      · intro hall m
        rcases hall m with ⟨k, hmk, a, hmin₁, hca₁⟩
        rcases hMinEx k with ⟨a', hmin₁', hmin₂', hceq, _⟩
        have heq := isMinPred_unique hmin₁ hmin₁'; subst heq
        exact ⟨k, hmk, a, hmin₂', hceq.mp hca₁⟩
      · intro hall m
        rcases hall m with ⟨k, hmk, a, hmin₂, hca₂⟩
        rcases hMinEx k with ⟨a', hmin₁', hmin₂', hceq, _⟩
        have heq := isMinPred_unique hmin₂ hmin₂'; subst heq
        exact ⟨k, hmk, a, hmin₁', hceq.mpr hca₂⟩
    -- Output set agreement
    have hOutEq : ∀ x : Nat, hOut H₁ (encodeList s) x ↔ hOut H₂ (encodeList s) x := by
      intro x
      rw [hout₁, hout₂]
      constructor
      · rintro ⟨k, hmin₁, hiff⟩
        rcases hMinEx k with ⟨a', hmin₁', hmin₂', hceq, _⟩
        have heq := isMinPred_unique hmin₁ hmin₁'; subst heq
        exact ⟨k, hmin₂', hceq.symm.trans (hiff.trans hColEq)⟩
      · rintro ⟨k, hmin₂, hiff⟩
        rcases hMinEx k with ⟨a', hmin₁', hmin₂', hceq, _⟩
        have heq := isMinPred_unique hmin₂ hmin₂'; subst heq
        exact ⟨k, hmin₁', hceq.trans (hiff.trans hColEq.symm)⟩
    -- Output set infinitude and above s
    have hOutInf : ∀ m : Nat, ∃ x : Nat, m ≤ x ∧ hOut H₁ (encodeList s) x := by
      intro m
      by_cases hC : hColor H₁ (encodeList s)
      · rcases hcol₁.mp hC m with ⟨k, hmk, a, hmin, hca⟩
        refine ⟨a, Nat.le_trans hmk (hMinGeK k a hmin), (hout₁ a).mpr ?_⟩
        exact ⟨k, hmin, ⟨fun _ => hC, fun _ => hca⟩⟩
      · have hnot : ∃ m₀ : Nat, ∀ k : Nat, m₀ ≤ k →
            ∀ a : Nat, IsMinPred (hStage H₁ (encodeList s) k) a →
              ¬ hColor H₁ (cantorPair (encodeList s) a + 1) := by
          apply Classical.byContradiction; intro hall
          apply hC
          apply hcol₁.mpr
          intro m₀
          apply Classical.byContradiction; intro hnone
          apply hall
          exact ⟨m₀, fun k hmk a hmin hca => hnone ⟨k, hmk, a, hmin, hca⟩⟩
        rcases hnot with ⟨m₀, hm₀⟩
        let k := Nat.max m m₀
        rcases hMinEx k with ⟨a, hmin, _, _, _⟩
        have hnca := hm₀ k (Nat.le_max_right m m₀) a hmin
        refine ⟨a, Nat.le_trans (Nat.le_max_left m m₀) (hMinGeK k a hmin), (hout₁ a).mpr ?_⟩
        exact ⟨k, hmin, ⟨fun h1 => False.elim (hnca h1), fun h1 => False.elim (hC h1)⟩⟩
    have hOutAb : ∀ x : Nat, hOut H₁ (encodeList s) x → AboveList s x := by
      intro x hx
      rcases (hout₁ x).mp hx with ⟨k, hmin, _⟩
      exact (hStageInd k).2.1 x hmin.1
    exact ⟨hColEq, hOutEq, hOutInf, hOutAb⟩

/-! ### Section 5: Syntactic compilation of `ValidRunArith` into `Arith2Form` (Part 3) -/

private def fNum : Nat → NumTerm
  | 0 => .zero
  | n + 1 => .succ (fNum n)

private theorem eval_fNum (env : Nat → Nat) : ∀ n : Nat, evalNumTerm env (fNum n) = n
  | 0 => rfl
  | n + 1 => by simp [fNum, evalNumTerm, eval_fNum env n]

private def fOr (a b : Arith2Form) : Arith2Form :=
  .not (.and (.not a) (.not b))

private def fImp (a b : Arith2Form) : Arith2Form :=
  .not (.and a (.not b))

private def fIff (a b : Arith2Form) : Arith2Form :=
  .and (fImp a b) (fImp b a)

private def fAll (v : Nat) (φ : Arith2Form) : Arith2Form :=
  .not (.ex v (.not φ))

private def fLe (t₁ t₂ : NumTerm) : Arith2Form :=
  fOr (.lt t₁ t₂) (.eq t₁ t₂)

private theorem eval_fOr (X : Nat → Prop) (env : Nat → Nat) (a b : Arith2Form) :
    evalArith2 X env (fOr a b) ↔ evalArith2 X env a ∨ evalArith2 X env b := by
  simp only [fOr, evalArith2]
  by_cases ha : evalArith2 X env a <;> by_cases hb : evalArith2 X env b <;> simp [ha, hb]

private theorem eval_fImp (X : Nat → Prop) (env : Nat → Nat) (a b : Arith2Form) :
    evalArith2 X env (fImp a b) ↔ (evalArith2 X env a → evalArith2 X env b) := by
  simp only [fImp, evalArith2]
  by_cases ha : evalArith2 X env a <;> by_cases hb : evalArith2 X env b <;> simp [ha, hb]

private theorem eval_fIff (X : Nat → Prop) (env : Nat → Nat) (a b : Arith2Form) :
    evalArith2 X env (fIff a b) ↔ (evalArith2 X env a ↔ evalArith2 X env b) := by
  simp only [fIff, evalArith2, eval_fImp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem eval_fAll (X : Nat → Prop) (env : Nat → Nat) (v : Nat) (φ : Arith2Form) :
    evalArith2 X env (fAll v φ) ↔ ∀ n : Nat, evalArith2 X (updateEnv env v n) φ := by
  simp only [fAll, evalArith2]
  constructor
  · intro h n
    apply Classical.byContradiction; intro hnot
    exact h ⟨n, hnot⟩
  · rintro hall ⟨n, hn⟩
    exact hn (hall n)

private theorem eval_fLe (X : Nat → Prop) (env : Nat → Nat) (t₁ t₂ : NumTerm) :
    evalArith2 X env (fLe t₁ t₂) ↔ evalNumTerm env t₁ ≤ evalNumTerm env t₂ := by
  rw [fLe, eval_fOr]
  simp only [evalArith2]
  omega

private def embedArith0 : Arith0Form → Arith2Form
  | .eq t₁ t₂ => .eq t₁ t₂
  | .lt t₁ t₂ => .lt t₁ t₂
  | .not φ => .not (embedArith0 φ)
  | .and φ ψ => .and (embedArith0 φ) (embedArith0 ψ)
  | .ex v φ => .ex v (embedArith0 φ)

private theorem eval_embedArith0 (X : Nat → Prop) (env : Nat → Nat) (φ : Arith0Form) :
    evalArith2 X env (embedArith0 φ) ↔ evalArith0 env φ := by
  induction φ generalizing env with
  | eq t₁ t₂ => rfl
  | lt t₁ t₂ => rfl
  | not φ ih => simp [embedArith0, evalArith2, evalArith0, ih]
  | and φ ψ ih₁ ih₂ => simp [embedArith0, evalArith2, evalArith0, ih₁, ih₂]
  | ex v φ ih =>
    simp only [embedArith0, evalArith2, evalArith0]
    exact exists_congr (fun n => ih (updateEnv env v n))

private def fApply0 (φ : Arith0Form) (v : Nat) : Arith2Form :=
  .ex 0 (.and (.eq (.var 0) (.var v)) (embedArith0 φ))

private theorem eval_fApply0 (X : Nat → Prop) (env : Nat → Nat) {φ : Arith0Form}
    (h0 : OnlyVar0 φ) {v : Nat} (hv : v ≠ 0) :
    evalArith2 X env (fApply0 φ v) ↔ evalArith0 (fun _ => env v) φ := by
  simp only [fApply0, evalArith2, evalNumTerm, updateEnv, ite_true, if_neg hv, eval_embedArith0]
  constructor
  · rintro ⟨n, hn, hφ⟩
    rw [hn] at hφ
    exact (h0 (updateEnv env 0 (env v)) (fun _ => env v) (by simp [updateEnv])).mp hφ
  · intro hφ
    exact ⟨env v, rfl, (h0 (updateEnv env 0 (env v)) (fun _ => env v) (by simp [updateEnv])).mpr hφ⟩

/-- Formula asserting `z = cantorPair a b` using fresh bound variable `t`. -/
private def fPair (a b z : NumTerm) (t : Nat) : Arith2Form :=
  .ex t (.and
    (.eq (.add (.var t) (.var t)) (.mul (.add a b) (.succ (.add a b))))
    (.eq z (.add (.var t) b)))

private theorem eval_fPair (X : Nat → Prop) (env : Nat → Nat)
    (a b z : NumTerm) (t : Nat)
    (ha : ∀ n : Nat, evalNumTerm (updateEnv env t n) a = evalNumTerm env a)
    (hb : ∀ n : Nat, evalNumTerm (updateEnv env t n) b = evalNumTerm env b)
    (hz : ∀ n : Nat, evalNumTerm (updateEnv env t n) z = evalNumTerm env z) :
    evalArith2 X env (fPair a b z t) ↔
      evalNumTerm env z = cantorPair (evalNumTerm env a) (evalNumTerm env b) := by
  simp only [fPair, evalArith2, evalNumTerm, updateEnv, ite_true, ha, hb, hz]
  have hev := mul_succ_even (evalNumTerm env a + evalNumTerm env b)
  unfold cantorPair
  constructor
  · rintro ⟨n, h1, h2⟩; omega
  · intro hz'; exact ⟨((evalNumTerm env a + evalNumTerm env b) *
      (evalNumTerm env a + evalNumTerm env b + 1)) / 2, by omega, by omega⟩

private theorem eval_fNum_update (env : Nat → Nat) (v n k : Nat) :
    evalNumTerm (updateEnv env v n) (fNum k) = evalNumTerm env (fNum k) := by
  rw [eval_fNum, eval_fNum]

private theorem eval_var_update (env : Nat → Nat) {w v : Nat} (hne : w ≠ v) (n : Nat) :
    evalNumTerm (updateEnv env v n) (.var w) = evalNumTerm env (.var w) := by
  simp [evalNumTerm, updateEnv, hne]

/-- Formula for `hIn X (env s) (env x)` using variables `20, 21, 22, 23`. -/
private def fHIn (s x : NumTerm) : Arith2Form :=
  .ex 20 (.and (fPair s x (.var 20) 22)
    (.ex 21 (.and (fPair (fNum 0) (.var 20) (.var 21) 23) (.mem (.var 21)))))

/-- Formula for `hOut X (env s) (env x)` using variables `20, 21, 22, 23`. -/
private def fHOut (s x : NumTerm) : Arith2Form :=
  .ex 20 (.and (fPair s x (.var 20) 22)
    (.ex 21 (.and (fPair (fNum 1) (.var 20) (.var 21) 23) (.mem (.var 21)))))

/-- Formula for `hColor X (env s)` using variables `20, 22`. -/
private def fHColor (s : NumTerm) : Arith2Form :=
  .ex 20 (.and (fPair (fNum 2) s (.var 20) 22) (.mem (.var 20)))

/-- Formula for `hStage X (env s) (env k) (env x)` using variables `20..25`. -/
private def fHStage (s k x : NumTerm) : Arith2Form :=
  .ex 20 (.and (fPair k x (.var 20) 23)
    (.ex 21 (.and (fPair s (.var 20) (.var 21) 24)
      (.ex 22 (.and (fPair (fNum 3) (.var 21) (.var 22) 25) (.mem (.var 22)))))))

private theorem eval_fHIn (X : Nat → Prop) (env : Nat → Nat) (s x : NumTerm)
    (hs : ∀ v n, 20 ≤ v → evalNumTerm (updateEnv env v n) s = evalNumTerm env s)
    (hx : ∀ v n, 20 ≤ v → evalNumTerm (updateEnv env v n) x = evalNumTerm env x)
    (hs2 : ∀ n₁ n₂, evalNumTerm (updateEnv (updateEnv env 20 n₁) 22 n₂) s = evalNumTerm env s)
    (hx2 : ∀ n₁ n₂, evalNumTerm (updateEnv (updateEnv env 20 n₁) 22 n₂) x = evalNumTerm env x) :
    evalArith2 X env (fHIn s x) ↔ hIn X (evalNumTerm env s) (evalNumTerm env x) := by
  dsimp only [fHIn, evalArith2]
  constructor
  · rintro ⟨p1, hp1, p2, hp2, hmem⟩
    rw [eval_fPair X (updateEnv env 20 p1) s x (.var 20) 22
      (fun n => by rw [hs2, hs 20 p1 (by decide)])
      (fun n => by rw [hx2, hx 20 p1 (by decide)])
      (fun n => eval_var_update _ (by decide) n)] at hp1
    rw [hs 20 p1 (by decide), hx 20 p1 (by decide)] at hp1
    simp only [evalNumTerm, updateEnv, ite_true] at hp1
    rw [eval_fPair X (updateEnv (updateEnv env 20 p1) 21 p2) (fNum 0) (.var 20) (.var 21) 23
      (fun n => eval_fNum_update _ _ n 0)
      (fun n => eval_var_update _ (by decide) n)
      (fun n => eval_var_update _ (by decide) n)] at hp2
    simp only [evalNumTerm, eval_fNum, updateEnv, ite_true, show (20 : Nat) ≠ 21 by decide,
      ite_false] at hp2
    simp only [evalNumTerm, updateEnv, ite_true] at hmem
    rw [hp2, hp1] at hmem
    exact hmem
  · intro hmem
    refine ⟨cantorPair (evalNumTerm env s) (evalNumTerm env x), ?_,
      cantorPair 0 (cantorPair (evalNumTerm env s) (evalNumTerm env x)), ?_, ?_⟩
    · rw [eval_fPair X (updateEnv env 20 _) s x (.var 20) 22
        (fun n => by rw [hs2, hs 20 _ (by decide)])
        (fun n => by rw [hx2, hx 20 _ (by decide)])
        (fun n => eval_var_update _ (by decide) n)]
      rw [hs 20 _ (by decide), hx 20 _ (by decide)]
      simp [evalNumTerm, updateEnv]
    · rw [eval_fPair X (updateEnv (updateEnv env 20 _) 21 _) (fNum 0) (.var 20) (.var 21) 23
        (fun n => eval_fNum_update _ _ n 0)
        (fun n => eval_var_update _ (by decide) n)
        (fun n => eval_var_update _ (by decide) n)]
      simp [evalNumTerm, eval_fNum, updateEnv]
    · simpa [evalNumTerm, updateEnv, hIn] using hmem

private theorem eval_fHOut (X : Nat → Prop) (env : Nat → Nat) (s x : NumTerm)
    (hs : ∀ v n, 20 ≤ v → evalNumTerm (updateEnv env v n) s = evalNumTerm env s)
    (hx : ∀ v n, 20 ≤ v → evalNumTerm (updateEnv env v n) x = evalNumTerm env x)
    (hs2 : ∀ n₁ n₂, evalNumTerm (updateEnv (updateEnv env 20 n₁) 22 n₂) s = evalNumTerm env s)
    (hx2 : ∀ n₁ n₂, evalNumTerm (updateEnv (updateEnv env 20 n₁) 22 n₂) x = evalNumTerm env x) :
    evalArith2 X env (fHOut s x) ↔ hOut X (evalNumTerm env s) (evalNumTerm env x) := by
  dsimp only [fHOut, evalArith2]
  constructor
  · rintro ⟨p1, hp1, p2, hp2, hmem⟩
    rw [eval_fPair X (updateEnv env 20 p1) s x (.var 20) 22
      (fun n => by rw [hs2, hs 20 p1 (by decide)])
      (fun n => by rw [hx2, hx 20 p1 (by decide)])
      (fun n => eval_var_update _ (by decide) n)] at hp1
    rw [hs 20 p1 (by decide), hx 20 p1 (by decide)] at hp1
    simp only [evalNumTerm, updateEnv, ite_true] at hp1
    rw [eval_fPair X (updateEnv (updateEnv env 20 p1) 21 p2) (fNum 1) (.var 20) (.var 21) 23
      (fun n => eval_fNum_update _ _ n 1)
      (fun n => eval_var_update _ (by decide) n)
      (fun n => eval_var_update _ (by decide) n)] at hp2
    simp only [evalNumTerm, eval_fNum, updateEnv, ite_true, show (20 : Nat) ≠ 21 by decide,
      ite_false] at hp2
    simp only [evalNumTerm, updateEnv, ite_true] at hmem
    rw [hp2, hp1] at hmem
    exact hmem
  · intro hmem
    refine ⟨cantorPair (evalNumTerm env s) (evalNumTerm env x), ?_,
      cantorPair 1 (cantorPair (evalNumTerm env s) (evalNumTerm env x)), ?_, ?_⟩
    · rw [eval_fPair X (updateEnv env 20 _) s x (.var 20) 22
        (fun n => by rw [hs2, hs 20 _ (by decide)])
        (fun n => by rw [hx2, hx 20 _ (by decide)])
        (fun n => eval_var_update _ (by decide) n)]
      rw [hs 20 _ (by decide), hx 20 _ (by decide)]
      simp [evalNumTerm, updateEnv]
    · rw [eval_fPair X (updateEnv (updateEnv env 20 _) 21 _) (fNum 1) (.var 20) (.var 21) 23
        (fun n => eval_fNum_update _ _ n 1)
        (fun n => eval_var_update _ (by decide) n)
        (fun n => eval_var_update _ (by decide) n)]
      simp [evalNumTerm, eval_fNum, updateEnv]
    · simpa [evalNumTerm, updateEnv, hOut] using hmem

private theorem eval_fHColor (X : Nat → Prop) (env : Nat → Nat) (s : NumTerm)
    (hs : ∀ v n, 20 ≤ v → evalNumTerm (updateEnv env v n) s = evalNumTerm env s)
    (hs2 : ∀ n₁ n₂, evalNumTerm (updateEnv (updateEnv env 20 n₁) 22 n₂) s = evalNumTerm env s) :
    evalArith2 X env (fHColor s) ↔ hColor X (evalNumTerm env s) := by
  dsimp only [fHColor, evalArith2]
  constructor
  · rintro ⟨p, hp, hmem⟩
    rw [eval_fPair X (updateEnv env 20 p) (fNum 2) s (.var 20) 22
      (fun n => eval_fNum_update _ _ n 2)
      (fun n => by rw [hs2, hs 20 p (by decide)])
      (fun n => eval_var_update _ (by decide) n)] at hp
    rw [hs 20 p (by decide)] at hp
    simp only [evalNumTerm, eval_fNum, updateEnv, ite_true] at hp
    simp only [evalNumTerm, updateEnv, ite_true] at hmem
    rw [hp] at hmem
    exact hmem
  · intro hmem
    refine ⟨cantorPair 2 (evalNumTerm env s), ?_, ?_⟩
    · rw [eval_fPair X (updateEnv env 20 _) (fNum 2) s (.var 20) 22
        (fun n => eval_fNum_update _ _ n 2)
        (fun n => by rw [hs2, hs 20 _ (by decide)])
        (fun n => eval_var_update _ (by decide) n)]
      rw [hs 20 _ (by decide)]
      simp [evalNumTerm, eval_fNum, updateEnv]
    · simpa [evalNumTerm, updateEnv, hColor] using hmem

private theorem eval_fHStage (X : Nat → Prop) (env : Nat → Nat) (s k x : NumTerm)
    (hs : ∀ env' : Nat → Nat, (∀ w < 20, env' w = env w) → evalNumTerm env' s = evalNumTerm env s)
    (hk : ∀ env' : Nat → Nat, (∀ w < 20, env' w = env w) → evalNumTerm env' k = evalNumTerm env k)
    (hx : ∀ env' : Nat → Nat, (∀ w < 20, env' w = env w) → evalNumTerm env' x = evalNumTerm env x) :
    evalArith2 X env (fHStage s k x) ↔
      hStage X (evalNumTerm env s) (evalNumTerm env k) (evalNumTerm env x) := by
  have hup1 : ∀ n1 w, w < 20 → updateEnv env 20 n1 w = env w := fun _ _ hw => by
    simp [updateEnv, Nat.ne_of_lt hw]
  have hup2 : ∀ n1 n2 w, w < 20 → updateEnv (updateEnv env 20 n1) 23 n2 w = env w := fun _ _ _ hw => by
    simp [updateEnv, Nat.ne_of_lt hw, Nat.ne_of_lt (Nat.lt_trans hw (by decide : 20 < 23))]
  have hup3 : ∀ n1 n2 w, w < 20 → updateEnv (updateEnv env 20 n1) 21 n2 w = env w := fun _ _ _ hw => by
    simp [updateEnv, Nat.ne_of_lt hw, Nat.ne_of_lt (Nat.lt_trans hw (by decide : 20 < 21))]
  have hup4 : ∀ n1 n2 n3 w, w < 20 →
      updateEnv (updateEnv (updateEnv env 20 n1) 21 n2) 24 n3 w = env w := fun _ _ _ _ hw => by
    simp [updateEnv, Nat.ne_of_lt hw,
      Nat.ne_of_lt (Nat.lt_trans hw (by decide : 20 < 21)),
      Nat.ne_of_lt (Nat.lt_trans hw (by decide : 20 < 24))]
  dsimp only [fHStage, evalArith2]
  constructor
  · rintro ⟨p1, hp1, p2, hp2, p3, hp3, hmem⟩
    rw [eval_fPair X _ k x (.var 20) 23
      (fun n => by rw [hk _ (hup2 p1 n), hk _ (hup1 p1)])
      (fun n => by rw [hx _ (hup2 p1 n), hx _ (hup1 p1)])
      (fun n => eval_var_update _ (by decide) n)] at hp1
    rw [hk _ (hup1 p1), hx _ (hup1 p1)] at hp1
    simp only [evalNumTerm, updateEnv, ite_true] at hp1
    rw [eval_fPair X _ s (.var 20) (.var 21) 24
      (fun n => by rw [hs _ (hup4 p1 p2 n), hs _ (hup3 p1 p2)])
      (fun n => eval_var_update _ (by decide) n)
      (fun n => eval_var_update _ (by decide) n)] at hp2
    rw [hs _ (hup3 p1 p2)] at hp2
    simp only [evalNumTerm, updateEnv, ite_true, show (20 : Nat) ≠ 21 by decide, ite_false] at hp2
    rw [eval_fPair X _ (fNum 3) (.var 21) (.var 22) 25
      (fun n => eval_fNum_update _ _ n 3)
      (fun n => eval_var_update _ (by decide) n)
      (fun n => eval_var_update _ (by decide) n)] at hp3
    simp only [evalNumTerm, eval_fNum, updateEnv, ite_true, show (21 : Nat) ≠ 22 by decide,
      ite_false] at hp3
    simp only [evalNumTerm, updateEnv, ite_true] at hmem
    rw [hp3, hp2, hp1] at hmem
    exact hmem
  · intro hmem
    refine ⟨cantorPair (evalNumTerm env k) (evalNumTerm env x), ?_,
      cantorPair (evalNumTerm env s) (cantorPair (evalNumTerm env k) (evalNumTerm env x)), ?_,
      cantorPair 3 (cantorPair (evalNumTerm env s) (cantorPair (evalNumTerm env k) (evalNumTerm env x))),
      ?_, ?_⟩
    · rw [eval_fPair X _ k x (.var 20) 23
        (fun n => by rw [hk _ (hup2 _ n), hk _ (hup1 _)])
        (fun n => by rw [hx _ (hup2 _ n), hx _ (hup1 _)])
        (fun n => eval_var_update _ (by decide) n)]
      rw [hk _ (hup1 _), hx _ (hup1 _)]
      simp [evalNumTerm, updateEnv]
    · rw [eval_fPair X _ s (.var 20) (.var 21) 24
        (fun n => by rw [hs _ (hup4 _ _ n), hs _ (hup3 _ _)])
        (fun n => eval_var_update _ (by decide) n)
        (fun n => eval_var_update _ (by decide) n)]
      rw [hs _ (hup3 _ _)]
      simp [evalNumTerm, updateEnv]
    · rw [eval_fPair X _ (fNum 3) (.var 21) (.var 22) 25
        (fun n => eval_fNum_update _ _ n 3)
        (fun n => eval_var_update _ (by decide) n)
        (fun n => eval_var_update _ (by decide) n)]
      simp [evalNumTerm, eval_fNum, updateEnv]
    · simpa [evalNumTerm, updateEnv, hStage] using hmem

/-- Formula for `IsMinPred (hStage X (env 1) (env 3)) (env aVar)` using bound var `6` (`y`). -/
private def fIsMinStage (aVar : Nat) : Arith2Form :=
  .and (fHStage (.var 1) (.var 3) (.var aVar))
    (fAll 6 (fImp (.lt (.var 6) (.var aVar)) (.not (fHStage (.var 1) (.var 3) (.var 6)))))

private theorem eval_fIsMinStage (X : Nat → Prop) (env : Nat → Nat) {aVar : Nat}
    (ha1 : aVar < 20) (ha6 : aVar ≠ 6) :
    evalArith2 X env (fIsMinStage aVar) ↔
      IsMinPred (hStage X (env 1) (env 3)) (env aVar) := by
  dsimp only [fIsMinStage, evalArith2]
  rw [eval_fHStage X env (.var 1) (.var 3) (.var aVar)
    (fun env' h => h 1 (by decide))
    (fun env' h => h 3 (by decide))
    (fun env' h => h aVar ha1)]
  rw [eval_fAll]
  simp only [eval_fImp, evalArith2, evalNumTerm, updateEnv, ite_true, if_neg ha6]
  have h6 : ∀ n : Nat,
      evalArith2 X (updateEnv env 6 n) (fHStage (.var 1) (.var 3) (.var 6)) ↔
      hStage X (env 1) (env 3) n := by
    intro n
    rw [eval_fHStage X (updateEnv env 6 n) (.var 1) (.var 3) (.var 6)
      (fun env' h => h 1 (by decide))
      (fun env' h => h 3 (by decide))
      (fun env' h => h 6 (by decide))]
    simp [evalNumTerm, updateEnv]
  simp only [h6]
  rfl

/-- Formula for `∃ s', s' = cantorPair (env 1) (env aVar) + 1 ∧ φ` using var `7` for `s'` and `15, 16` scratch. -/
private def fWithSnoc (aVar : Nat) (φ : Arith2Form) : Arith2Form :=
  .ex 7 (.and (.ex 15 (.and (fPair (.var 1) (.var aVar) (.var 15) 16)
    (.eq (.var 7) (.succ (.var 15))))) φ)

private theorem eval_fWithSnoc' (X : Nat → Prop) (env : Nat → Nat) {aVar : Nat}
    (ha : aVar < 7) (φ : Arith2Form) :
    evalArith2 X env (fWithSnoc aVar φ) ↔
      evalArith2 X (updateEnv env 7 (cantorPair (env 1) (env aVar) + 1)) φ := by
  dsimp only [fWithSnoc, evalArith2]
  have ha7 : aVar ≠ 7 := Nat.ne_of_lt ha
  have ha15 : aVar ≠ 15 := Nat.ne_of_lt (Nat.lt_trans ha (by decide))
  have ha16 : aVar ≠ 16 := Nat.ne_of_lt (Nat.lt_trans ha (by decide))
  have hcond : ∀ n : Nat,
      (∃ p, evalArith2 X (updateEnv (updateEnv env 7 n) 15 p)
        (fPair (.var 1) (.var aVar) (.var 15) 16) ∧
        evalNumTerm (updateEnv (updateEnv env 7 n) 15 p) (.var 7) =
        evalNumTerm (updateEnv (updateEnv env 7 n) 15 p) (.succ (.var 15))) ↔
      n = cantorPair (env 1) (env aVar) + 1 := by
    intro n
    constructor
    · rintro ⟨p, hp, heq⟩
      rw [eval_fPair X _ (.var 1) (.var aVar) (.var 15) 16
        (fun _ => eval_var_update _ (by decide) _)
        (fun _ => eval_var_update _ ha16 _)
        (fun _ => eval_var_update _ (by decide) _)] at hp
      simp only [evalNumTerm, updateEnv, ite_true,
        show (1 : Nat) ≠ 15 by decide, show (1 : Nat) ≠ 7 by decide,
        ha15, ha7, show (7 : Nat) ≠ 15 by decide, ite_false] at hp heq
      rw [heq, hp]
    · rintro rfl
      refine ⟨cantorPair (env 1) (env aVar), ?_, ?_⟩
      · rw [eval_fPair X _ (.var 1) (.var aVar) (.var 15) 16
          (fun _ => eval_var_update _ (by decide) _)
          (fun _ => eval_var_update _ ha16 _)
          (fun _ => eval_var_update _ (by decide) _)]
        simp [evalNumTerm, updateEnv, ha15, ha7]
      · simp [evalNumTerm, updateEnv]
  constructor
  · rintro ⟨n, h1, h2⟩
    have hn := (hcond n).mp h1
    subst hn; exact h2
  · intro hφ
    exact ⟨cantorPair (env 1) (env aVar) + 1, (hcond _).mpr rfl, hφ⟩

/-- Full syntactic `Arith2Form` encoding `ValidRunArith`.
    Variable allocation:
    1 = s, 2 = x, 3 = k, 4 = a, 5 = m, 6 = y (in fIsMinStage), 7 = s' (in fWithSnoc),
    15..16 = snoc scratch, 20..25 = packH scratch. Variable 0 is never bound outside fApply0. -/
private def formValidRun (φLeaf φColor : Arith0Form) : Arith2Form :=
  let rootRule := fAll 2 (fHIn .zero (.var 2))
  let leafRule := fImp (fApply0 φLeaf 1)
    (.and
      (fIff (fHColor (.var 1)) (fApply0 φColor 1))
      (fAll 2 (fIff (fHOut (.var 1) (.var 2)) (fHIn (.var 1) (.var 2)))))
  let stg0Rule := fAll 2 (fIff (fHStage (.var 1) .zero (.var 2)) (fHIn (.var 1) (.var 2)))
  let stepRule := fAll 3 (fAll 4 (fImp (fIsMinStage 4)
    (fWithSnoc 4 (.and
      (fAll 2 (fIff (fHIn (.var 7) (.var 2))
        (.and (fHStage (.var 1) (.var 3) (.var 2)) (.lt (.var 4) (.var 2)))))
      (fAll 2 (fIff (fHStage (.var 1) (.succ (.var 3)) (.var 2))
        (fHOut (.var 7) (.var 2))))))))
  let colRule := fIff (fHColor (.var 1))
    (fAll 5 (.ex 3 (.and (fLe (.var 5) (.var 3))
      (.ex 4 (.and (fIsMinStage 4) (fWithSnoc 4 (fHColor (.var 7))))))))
  let outRule := fAll 2 (fIff (fHOut (.var 1) (.var 2))
    (.ex 3 (.and (fIsMinStage 2)
      (fWithSnoc 2 (fIff (fHColor (.var 7)) (fHColor (.var 1)))))))
  let branchRule := fImp (.not (fApply0 φLeaf 1))
    (.and stg0Rule (.and stepRule (.and colRule outRule)))
  .and rootRule (fAll 1 (.and leafRule branchRule))

private theorem eval_formValidRun (φLeaf φColor : Arith0Form)
    (hL0 : OnlyVar0 φLeaf) (hC0 : OnlyVar0 φColor) (X : Nat → Prop) (env : Nat → Nat) :
    evalArith2 X env (formValidRun φLeaf φColor) ↔
      ValidRunArith (fun s => evalArith0 (fun _ => s) φLeaf)
                    (fun s => evalArith0 (fun _ => s) φColor) X := by
  -- Helper lemmas for fHIn/fHOut/fHColor/fHStage on low-numbered vars
  have hInLow : ∀ (e : Nat → Nat) (v1 v2 : Nat), v1 < 20 → v2 < 20 →
      (evalArith2 X e (fHIn (.var v1) (.var v2)) ↔ hIn X (e v1) (e v2)) := by
    intro e v1 v2 h1 h2
    exact eval_fHIn X e (.var v1) (.var v2)
      (fun v n hv => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 hv)])
      (fun v n hv => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hv)])
      (fun n1 n2 => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt h1,
        Nat.ne_of_lt (Nat.lt_trans h1 (by decide : 20 < 22))])
      (fun n1 n2 => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt h2,
        Nat.ne_of_lt (Nat.lt_trans h2 (by decide : 20 < 22))])
  have hInZero : ∀ (e : Nat → Nat) (v2 : Nat), v2 < 20 →
      (evalArith2 X e (fHIn .zero (.var v2)) ↔ hIn X 0 (e v2)) := by
    intro e v2 h2
    exact eval_fHIn X e .zero (.var v2)
      (fun _ _ _ => rfl)
      (fun v n hv => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hv)])
      (fun _ _ => rfl)
      (fun n1 n2 => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt h2,
        Nat.ne_of_lt (Nat.lt_trans h2 (by decide : 20 < 22))])
  have hOutLow : ∀ (e : Nat → Nat) (v1 v2 : Nat), v1 < 20 → v2 < 20 →
      (evalArith2 X e (fHOut (.var v1) (.var v2)) ↔ hOut X (e v1) (e v2)) := by
    intro e v1 v2 h1 h2
    exact eval_fHOut X e (.var v1) (.var v2)
      (fun v n hv => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 hv)])
      (fun v n hv => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hv)])
      (fun n1 n2 => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt h1,
        Nat.ne_of_lt (Nat.lt_trans h1 (by decide : 20 < 22))])
      (fun n1 n2 => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt h2,
        Nat.ne_of_lt (Nat.lt_trans h2 (by decide : 20 < 22))])
  have hColLow : ∀ (e : Nat → Nat) (v1 : Nat), v1 < 20 →
      (evalArith2 X e (fHColor (.var v1)) ↔ hColor X (e v1)) := by
    intro e v1 h1
    exact eval_fHColor X e (.var v1)
      (fun v n hv => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 hv)])
      (fun n1 n2 => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt h1,
        Nat.ne_of_lt (Nat.lt_trans h1 (by decide : 20 < 22))])
  have hStgZero : ∀ (e : Nat → Nat),
      evalArith2 X e (fHStage (.var 1) .zero (.var 2)) ↔ hStage X (e 1) 0 (e 2) := by
    intro e
    exact eval_fHStage X e (.var 1) .zero (.var 2)
      (fun e' h => h 1 (by decide)) (fun _ _ => rfl) (fun e' h => h 2 (by decide))
  have hStgVar : ∀ (e : Nat → Nat),
      evalArith2 X e (fHStage (.var 1) (.var 3) (.var 2)) ↔ hStage X (e 1) (e 3) (e 2) := by
    intro e
    exact eval_fHStage X e (.var 1) (.var 3) (.var 2)
      (fun e' h => h 1 (by decide)) (fun e' h => h 3 (by decide)) (fun e' h => h 2 (by decide))
  have hStgSucc : ∀ (e : Nat → Nat),
      evalArith2 X e (fHStage (.var 1) (.succ (.var 3)) (.var 2)) ↔
        hStage X (e 1) (e 3 + 1) (e 2) := by
    intro e
    exact eval_fHStage X e (.var 1) (.succ (.var 3)) (.var 2)
      (fun e' h => h 1 (by decide))
      (fun e' h => by simp [evalNumTerm, h 3 (by decide)])
      (fun e' h => h 2 (by decide))
  unfold formValidRun ValidRunArith ValidNodeAt
  dsimp only [evalArith2]
  rw [eval_fAll, eval_fAll]
  apply and_congr
  · apply forall_congr'; intro x
    rw [hInZero _ 2 (by decide)]
    simp [updateEnv]
  · apply forall_congr'; intro s
    dsimp only [evalArith2]
    apply and_congr
    · -- Leaf rule
      rw [eval_fImp, eval_fApply0 X _ hL0 (by decide)]
      simp only [updateEnv, ite_true]
      apply imp_congr_right; intro _
      dsimp only [evalArith2]
      apply and_congr
      · rw [eval_fIff, hColLow _ 1 (by decide), eval_fApply0 X _ hC0 (by decide)]
        simp [updateEnv]
      · rw [eval_fAll]
        apply forall_congr'; intro x
        rw [eval_fIff, hOutLow _ 1 2 (by decide) (by decide),
          hInLow _ 1 2 (by decide) (by decide)]
        simp [updateEnv]
    · -- Branch rule
      rw [eval_fImp]
      dsimp only [evalArith2]
      rw [eval_fApply0 X _ hL0 (by decide)]
      simp only [updateEnv, ite_true]
      apply imp_congr_right; intro _
      apply and_congr
      · -- stg0Rule
        rw [eval_fAll]
        apply forall_congr'; intro x
        rw [eval_fIff, hStgZero, hInLow _ 1 2 (by decide) (by decide)]
        simp [updateEnv]
      · apply and_congr
        · -- stepRule
          rw [eval_fAll]
          apply forall_congr'; intro k
          rw [eval_fAll]
          apply forall_congr'; intro a
          rw [eval_fImp, eval_fIsMinStage X _ (by decide) (by decide),
            eval_fWithSnoc' X _ (by decide)]
          simp only [updateEnv, ite_true, show (1 : Nat) ≠ 4 by decide,
            show (1 : Nat) ≠ 3 by decide, show (3 : Nat) ≠ 4 by decide, ite_false]
          apply imp_congr_right; intro _
          dsimp only [evalArith2]
          apply and_congr
          · rw [eval_fAll]
            apply forall_congr'; intro x
            rw [eval_fIff, hInLow _ 7 2 (by decide) (by decide)]
            dsimp only [evalArith2]
            rw [hStgVar]
            simp [evalNumTerm, updateEnv]
          · rw [eval_fAll]
            apply forall_congr'; intro x
            rw [eval_fIff, hStgSucc, hOutLow _ 7 2 (by decide) (by decide)]
            simp [updateEnv]
        · apply and_congr
          · -- colRule
            rw [eval_fIff, hColLow _ 1 (by decide), eval_fAll]
            simp only [updateEnv, ite_true]
            apply iff_congr Iff.rfl
            apply forall_congr'; intro m
            dsimp only [evalArith2]
            apply exists_congr; intro k
            rw [eval_fLe]
            simp only [evalNumTerm, updateEnv, ite_true, show (5 : Nat) ≠ 3 by decide, ite_false]
            apply and_congr_right; intro _
            apply exists_congr; intro a
            rw [eval_fIsMinStage X _ (by decide) (by decide), eval_fWithSnoc' X _ (by decide),
              hColLow _ 7 (by decide)]
            simp [updateEnv]
          · -- outRule
            rw [eval_fAll]
            apply forall_congr'; intro x
            rw [eval_fIff, hOutLow _ 1 2 (by decide) (by decide)]
            simp only [updateEnv, ite_true, show (1 : Nat) ≠ 2 by decide, ite_false]
            apply iff_congr Iff.rfl
            apply exists_congr; intro k
            dsimp only [evalArith2]
            rw [eval_fIsMinStage X _ (by decide) (by decide), eval_fWithSnoc' X _ (by decide),
              eval_fIff, hColLow _ 7 (by decide), hColLow _ 1 (by decide)]
            simp [updateEnv]

private def natInf : InfSet where
  val i := i
  strictMono _ _ h := h

/-- Part 3: Solovay-Clote Hyperarithmetical Basis Theorem. -/
private theorem part3_hyp_basis (φLeaf φColor : Arith0Form)
    (hL0 : OnlyVar0 φLeaf) (hC0 : OnlyVar0 φColor)
    (ht : ClopenAt (arithCode φLeaf φColor) []) :
    ∃ (B : InfSet) (c : Bool),
      IsHomogeneous (arithCode φLeaf φColor) B c ∧ IsHyp (InRange B) := by
  let code := arithCode φLeaf φColor
  let isLeaf : Nat → Prop := fun s => evalArith0 (fun _ => s) φLeaf
  let isColor : Nat → Prop := fun s => evalArith0 (fun _ => s) φColor
  have hMatchLeaf : ∀ s : List Nat, isLeaf (encodeList s) ↔ (code s).isSome := by
    intro s
    dsimp only [isLeaf, code, arithCode]
    by_cases hL : evalArith0 (fun _ => encodeList s) φLeaf
    · simp [hL]
    · simp [hL]
  have hMatchColor : ∀ s : List Nat, isLeaf (encodeList s) →
      (isColor (encodeList s) ↔ code s = some true) := by
    intro s hL
    dsimp only [isLeaf, isColor, code, arithCode] at hL ⊢
    rw [if_pos hL]
    by_cases hC : evalArith0 (fun _ => encodeList s) φColor
    · simp [hC]
    · simp [hC]
  have hAb : AboveAll [] natInf := fun _ _ _ h => by cases h
  rcases clopen_ramsey_local ht natInf hAb with ⟨res⟩
  let H₀ := packH res.inR res.outR res.colR res.stgR
  -- Show ValidRunArith isLeaf isColor H₀
  -- Note: res.valid_sub uses isLeafCode/isColorCode; we adjust H₀ on non-list codes?
  -- Wait: encodeList is surjective? Let's check: res.valid_sub covers all encoded lists,
  -- and we can define H₁ so that on every `s : Nat` that is NOT in the range of `encodeList`,
  -- H₁ has empty in/out/stage and col = isColor s (matching validNodeAt_empty)!
  -- Even simpler: let's define `H₁` by copying H₀ on `encodeList l` and empty elsewhere!
  let isEnc (n : Nat) : Prop := ∃ l : List Nat, encodeList l = n
  let inR1 : Nat → Nat → Prop := fun n x => isEnc n ∧ res.inR n x
  let outR1 : Nat → Nat → Prop := fun n x => isEnc n ∧ res.outR n x
  let colR1 : Nat → Prop := fun n => (isEnc n ∧ res.colR n) ∨ (¬ isEnc n ∧ isLeaf n ∧ isColor n)
  let stgR1 : Nat → Nat → Nat → Prop := fun n k x => isEnc n ∧ res.stgR n k x
  let H₁ := packH inR1 outR1 colR1 stgR1
  have hValid1 : ValidRunArith isLeaf isColor H₁ := by
    constructor
    · intro x
      rw [packH_in]
      refine ⟨⟨[], rfl⟩, (res.in_root x).mpr ⟨x, rfl⟩⟩
    · intro n
      by_cases hEnc : isEnc n
      · rcases hEnc with ⟨l, rfl⟩
        have hV0 := res.valid_sub l ⟨l, rfl⟩
        -- Convert isLeafCode/isColorCode to isLeaf/isColor on `encodeList l`
        have hIL : isLeafCode code (encodeList l) ↔ isLeaf (encodeList l) := by
          constructor
          · rintro ⟨t, ht', hsome⟩
            rw [← encodeList_inj ht']; exact (hMatchLeaf t).mpr hsome
          · intro hL; exact ⟨l, rfl, (hMatchLeaf l).mp hL⟩
        have hIC : isLeaf (encodeList l) →
            (isColorCode code (encodeList l) ↔ isColor (encodeList l)) := by
          intro hL
          constructor
          · rintro ⟨t, ht', hct⟩
            have htl := encodeList_inj ht'; subst htl
            exact (hMatchColor t hL).mpr hct
          · intro hC; exact ⟨l, rfl, (hMatchColor l hL).mp hC⟩
        have hV0' : ValidNodeAt isLeaf isColor H₀ (encodeList l) := by
          constructor
          · intro hL
            rcases hV0.1 (hIL.mpr hL) with ⟨hc, ho⟩
            exact ⟨hc.trans (hIC hL), ho⟩
          · intro hNL
            exact hV0.2 (fun h => hNL (hIL.mp h))
        apply validNodeAt_of_equiv hV0'
        · intro x; rw [packH_in, packH_in]; exact ⟨fun h => ⟨⟨l, rfl⟩, h⟩, fun h => h.2⟩
        · intro x; rw [packH_out, packH_out]; exact ⟨fun h => ⟨⟨l, rfl⟩, h⟩, fun h => h.2⟩
        · rw [packH_color, packH_color]
          exact ⟨fun h => Or.inl ⟨⟨l, rfl⟩, h⟩,
            fun h => by rcases h with ⟨_, h⟩ | ⟨hno, _⟩; exact h; exact False.elim (hno ⟨l, rfl⟩)⟩
        · intro k x; rw [packH_stage, packH_stage]; exact ⟨fun h => ⟨⟨l, rfl⟩, h⟩, fun h => h.2⟩
        · intro a x
          have hsn : cantorPair (encodeList l) a + 1 = encodeList (l ++ [a]) :=
            (encodeList_snoc l a).symm
          rw [hsn, packH_in, packH_in]
          exact ⟨fun h => ⟨⟨l ++ [a], rfl⟩, h⟩, fun h => h.2⟩
        · intro a x
          have hsn : cantorPair (encodeList l) a + 1 = encodeList (l ++ [a]) :=
            (encodeList_snoc l a).symm
          rw [hsn, packH_out, packH_out]
          exact ⟨fun h => ⟨⟨l ++ [a], rfl⟩, h⟩, fun h => h.2⟩
        · intro a
          have hsn : cantorPair (encodeList l) a + 1 = encodeList (l ++ [a]) :=
            (encodeList_snoc l a).symm
          rw [hsn, packH_color, packH_color]
          exact ⟨fun h => Or.inl ⟨⟨l ++ [a], rfl⟩, h⟩,
            fun h => by rcases h with ⟨_, h⟩ | ⟨hno, _⟩; exact h; exact False.elim (hno ⟨l ++ [a], rfl⟩)⟩
      · apply validNodeAt_empty
        · intro x; rw [packH_in]; exact fun h => hEnc h.1
        · intro x; rw [packH_out]; exact fun h => hEnc h.1
        · intro k x; rw [packH_stage]; exact fun h => hEnc h.1
        · intro hL; rw [packH_color]
          constructor
          · rintro (⟨he, _⟩ | ⟨_, _, hc⟩); exact False.elim (hEnc he); exact hc
          · intro hc; exact Or.inr ⟨hEnc, hL, hc⟩
        · intro hNL; rw [packH_color]
          rintro (⟨he, _⟩ | ⟨_, hL, _⟩); exact hEnc he; exact hNL hL
  have hOut1 : ∀ x : Nat, hOut H₁ 0 x ↔ InRange res.outSet x := by
    intro x
    rw [packH_out]
    exact ⟨fun h => (res.out_root x).mp h.2, fun h => ⟨⟨[], rfl⟩, (res.out_root x).mpr h⟩⟩
  -- Uniqueness: every ValidRunArith H agrees with H₁ on hOut H 0
  have hUniq : ∀ H : Nat → Prop, ValidRunArith isLeaf isColor H →
      ∀ x : Nat, hOut H 0 x ↔ InRange res.outSet x := by
    intro H hVH x
    have hu := validRun_unique_aux hMatchLeaf hValid1 hVH ht
      (fun m => ⟨m, Nat.le_refl m, hValid1.1 m⟩)
      (fun _ _ _ h => by cases h)
      (fun y => ⟨fun _ => hVH.1 y, fun _ => hValid1.1 y⟩)
    exact (hu.2.1 x).symm.trans (hOut1 x)
  -- Compile into Sigma^1_1 and Pi^1_1 formulas
  let fOutRoot := fHOut .zero (.var 0)
  have hEvalOutRoot : ∀ (H : Nat → Prop) (n : Nat),
      evalArith2 H (fun _ => n) fOutRoot ↔ hOut H 0 n := by
    intro H n
    exact eval_fHOut H (fun _ => n) .zero (.var 0)
      (fun _ _ _ => rfl)
      (fun v _ hv => by simp [evalNumTerm, updateEnv, Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 20) hv)])
      (fun _ _ => rfl)
      (fun _ _ => by simp [evalNumTerm, updateEnv])
  refine ⟨res.outSet, res.color, ?_, ?_, ?_⟩
  · intro C hCB
    rcases res.homog C hCB with ⟨k, hk, hnone⟩
    exact ⟨k, hk, hnone⟩
  · -- IsSigma11 (InRange res.outSet)
    refine ⟨.and (formValidRun φLeaf φColor) fOutRoot, ?_⟩
    intro n
    constructor
    · intro hn
      refine ⟨H₁, ?_⟩
      dsimp only [evalArith2]
      rw [eval_formValidRun φLeaf φColor hL0 hC0, hEvalOutRoot]
      exact ⟨hValid1, (hOut1 n).mpr hn⟩
    · rintro ⟨H, hH⟩
      dsimp only [evalArith2] at hH
      rw [eval_formValidRun φLeaf φColor hL0 hC0, hEvalOutRoot] at hH
      exact (hUniq H hH.1 n).mp hH.2
  · -- IsPi11 (InRange res.outSet)
    refine ⟨fImp (formValidRun φLeaf φColor) fOutRoot, ?_⟩
    intro n
    constructor
    · intro hn H
      rw [eval_fImp, eval_formValidRun φLeaf φColor hL0 hC0, hEvalOutRoot]
      intro hVH
      exact (hUniq H hVH n).mpr hn
    · intro hall
      have h1 := hall H₁
      rw [eval_fImp, eval_formValidRun φLeaf φColor hL0 hC0, hEvalOutRoot] at h1
      exact (hOut1 n).mp (h1 hValid1)

/-! ### Section 6: Properness of Sigma^1_1, Pi^1_1, and IsHyp via diagonalization (Part 4) -/

private def encodeTerm : NumTerm → Nat
  | .var v => cantorPair 0 v
  | .zero => cantorPair 1 0
  | .succ t => cantorPair 2 (encodeTerm t)
  | .add t₁ t₂ => cantorPair 3 (cantorPair (encodeTerm t₁) (encodeTerm t₂))
  | .mul t₁ t₂ => cantorPair 4 (cantorPair (encodeTerm t₁) (encodeTerm t₂))

private theorem encodeTerm_inj : ∀ {t₁ t₂ : NumTerm}, encodeTerm t₁ = encodeTerm t₂ → t₁ = t₂
  | .var v₁, .var v₂, h => congrArg NumTerm.var (cantorPair_inj h).2
  | .zero, .zero, _ => rfl
  | .succ t₁, .succ t₂, h => congrArg NumTerm.succ (encodeTerm_inj (cantorPair_inj h).2)
  | .add a₁ b₁, .add a₂ b₂, h => by
    rcases cantorPair_inj (cantorPair_inj h).2 with ⟨ha, hb⟩
    rw [encodeTerm_inj ha, encodeTerm_inj hb]
  | .mul a₁ b₁, .mul a₂ b₂, h => by
    rcases cantorPair_inj (cantorPair_inj h).2 with ⟨ha, hb⟩
    rw [encodeTerm_inj ha, encodeTerm_inj hb]
  | .var _, .zero, h => absurd (cantorPair_inj h).1 (by decide)
  | .var _, .succ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .var _, .add _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .var _, .mul _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .zero, .var _, h => absurd (cantorPair_inj h).1 (by decide)
  | .zero, .succ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .zero, .add _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .zero, .mul _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .succ _, .var _, h => absurd (cantorPair_inj h).1 (by decide)
  | .succ _, .zero, h => absurd (cantorPair_inj h).1 (by decide)
  | .succ _, .add _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .succ _, .mul _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .add _ _, .var _, h => absurd (cantorPair_inj h).1 (by decide)
  | .add _ _, .zero, h => absurd (cantorPair_inj h).1 (by decide)
  | .add _ _, .succ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .add _ _, .mul _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .mul _ _, .var _, h => absurd (cantorPair_inj h).1 (by decide)
  | .mul _ _, .zero, h => absurd (cantorPair_inj h).1 (by decide)
  | .mul _ _, .succ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .mul _ _, .add _ _, h => absurd (cantorPair_inj h).1 (by decide)

private def encodeForm2 : Arith2Form → Nat
  | .eq t₁ t₂ => cantorPair 0 (cantorPair (encodeTerm t₁) (encodeTerm t₂))
  | .lt t₁ t₂ => cantorPair 1 (cantorPair (encodeTerm t₁) (encodeTerm t₂))
  | .mem t => cantorPair 2 (encodeTerm t)
  | .not φ => cantorPair 3 (encodeForm2 φ)
  | .and φ ψ => cantorPair 4 (cantorPair (encodeForm2 φ) (encodeForm2 ψ))
  | .ex v φ => cantorPair 5 (cantorPair v (encodeForm2 φ))

private theorem encodeForm2_inj :
    ∀ {φ₁ φ₂ : Arith2Form}, encodeForm2 φ₁ = encodeForm2 φ₂ → φ₁ = φ₂
  | .eq a₁ b₁, .eq a₂ b₂, h => by
    rcases cantorPair_inj (cantorPair_inj h).2 with ⟨ha, hb⟩
    rw [encodeTerm_inj ha, encodeTerm_inj hb]
  | .lt a₁ b₁, .lt a₂ b₂, h => by
    rcases cantorPair_inj (cantorPair_inj h).2 with ⟨ha, hb⟩
    rw [encodeTerm_inj ha, encodeTerm_inj hb]
  | .mem t₁, .mem t₂, h => congrArg Arith2Form.mem (encodeTerm_inj (cantorPair_inj h).2)
  | .not φ₁, .not φ₂, h => congrArg Arith2Form.not (encodeForm2_inj (cantorPair_inj h).2)
  | .and a₁ b₁, .and a₂ b₂, h => by
    rcases cantorPair_inj (cantorPair_inj h).2 with ⟨ha, hb⟩
    rw [encodeForm2_inj ha, encodeForm2_inj hb]
  | .ex v₁ φ₁, .ex v₂ φ₂, h => by
    rcases cantorPair_inj (cantorPair_inj h).2 with ⟨hv, hφ⟩
    rw [hv, encodeForm2_inj hφ]
  | .eq _ _, .lt _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .eq _ _, .mem _, h => absurd (cantorPair_inj h).1 (by decide)
  | .eq _ _, .not _, h => absurd (cantorPair_inj h).1 (by decide)
  | .eq _ _, .and _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .eq _ _, .ex _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .lt _ _, .eq _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .lt _ _, .mem _, h => absurd (cantorPair_inj h).1 (by decide)
  | .lt _ _, .not _, h => absurd (cantorPair_inj h).1 (by decide)
  | .lt _ _, .and _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .lt _ _, .ex _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .mem _, .eq _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .mem _, .lt _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .mem _, .not _, h => absurd (cantorPair_inj h).1 (by decide)
  | .mem _, .and _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .mem _, .ex _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .not _, .eq _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .not _, .lt _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .not _, .mem _, h => absurd (cantorPair_inj h).1 (by decide)
  | .not _, .and _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .not _, .ex _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .and _ _, .eq _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .and _ _, .lt _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .and _ _, .mem _, h => absurd (cantorPair_inj h).1 (by decide)
  | .and _ _, .not _, h => absurd (cantorPair_inj h).1 (by decide)
  | .and _ _, .ex _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .ex _ _, .eq _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .ex _ _, .lt _ _, h => absurd (cantorPair_inj h).1 (by decide)
  | .ex _ _, .mem _, h => absurd (cantorPair_inj h).1 (by decide)
  | .ex _ _, .not _, h => absurd (cantorPair_inj h).1 (by decide)
  | .ex _ _, .and _ _, h => absurd (cantorPair_inj h).1 (by decide)

private theorem part4_non_degeneracy :
    (∃ D₁ : Nat → Prop, ¬ IsSigma11 D₁ ∧ ¬ IsHyp D₁) ∧
    (∃ D₂ : Nat → Prop, ¬ IsPi11 D₂ ∧ ¬ IsHyp D₂) := by
  constructor
  · let D₁ : Nat → Prop := fun n =>
      ∀ φ : Arith2Form, encodeForm2 φ = n → ¬ ∃ X : Nat → Prop, evalArith2 X (fun _ => n) φ
    have hNot : ¬ IsSigma11 D₁ := by
      rintro ⟨φ, hφ⟩
      let n := encodeForm2 φ
      have hiff := hφ n
      have hno : ¬ ∃ X : Nat → Prop, evalArith2 X (fun _ => n) φ := fun hex =>
        (hiff.mpr hex) φ rfl hex
      have hD : D₁ n := fun ψ hψ => by
        have heq := encodeForm2_inj hψ
        subst heq
        exact hno
      exact hno (hiff.mp hD)
    exact ⟨D₁, hNot, fun h => hNot h.1⟩
  · let D₂ : Nat → Prop := fun n =>
      ∀ φ : Arith2Form, encodeForm2 φ = n → ¬ ∀ X : Nat → Prop, evalArith2 X (fun _ => n) φ
    have hNot : ¬ IsPi11 D₂ := by
      rintro ⟨φ, hφ⟩
      let n := encodeForm2 φ
      have hiff := hφ n
      have hno : ¬ ∀ X : Nat → Prop, evalArith2 X (fun _ => n) φ := fun hall =>
        (hiff.mpr hall) φ rfl hall
      have hD : D₂ n := fun ψ hψ => by
        have heq := encodeForm2_inj hψ
        subst heq
        exact hno
      exact hno (hiff.mp hD)
    exact ⟨D₂, hNot, fun h => hNot h.2⟩

end OMA.P_mo_314621

theorem OMA.solution : type_of% @OMA.S_mo_314621.main := by
  exact ⟨OMA.P_mo_314621.part1_clopen_ramsey,
    OMA.P_mo_314621.part2_barrier_char,
    OMA.P_mo_314621.part3_hyp_basis,
    OMA.P_mo_314621.part4_non_degeneracy⟩
