import OMAStatements.S_oeis_a271865

-- Credit: @vavo
/-!
Take a record at index j. Its square gives a fresh record at j²+1 followed
by a strict drop. A missing label would have to survive *two* transitions
between peaks of the address sequence around each sufficiently late record
of this form. Put m = j². The central palindrome of width indices from m
down to 0 and back to m acts on ranks by P m. A zero rank means capture.

Writing b = term (m+1), c = term (m+2), a survivor forces two live inputs
d,e below b. Either P m d is below the drop b-c and e is its successor,
or e + P m d = b + (b-c). The two hypotheses separately exclude these
finite patterns at all sufficiently late lifted records.

The state, address and single reversal lemmas below are adapted from
@thehalvo's oeis-a271865.R1, including the rank idea of @nijv. The
peak viewpoint builds on @brennanmceachran's desk note 2447012.
-/

namespace OMA.R_oeis_a271865_R2
open OMA.S_oeis_a271865

/-- Eventual exclusion of the successor pair below the drop. -/
def H1 : Prop :=
  let T (i d : ℕ) := if d = 0 then 0 else if d ≤ term i then term i - d else d-1
  let P : ℕ → ℕ → ℕ := Nat.rec (T 0) (fun i f => T (i+1) ∘ f ∘ T (i+1))
  ∃ N : ℕ, ∀ j ≥ N, (∀ i < j, term i < term j) →
    let m := j^2
    let b := term (m+1)
    let c := term (m+2)
    ∀ d e : ℕ, 0 < d → d < b → 0 < P m d → 0 < e → e < b → 0 < P m e →
      P m d + c < b → e ≠ P m d + 1

/-- Eventual exclusion of the reflected pair. -/
def H2 : Prop :=
  let T (i d : ℕ) := if d = 0 then 0 else if d ≤ term i then term i - d else d-1
  let P : ℕ → ℕ → ℕ := Nat.rec (T 0) (fun i f => T (i+1) ∘ f ∘ T (i+1))
  ∃ N : ℕ, ∀ j ≥ N, (∀ i < j, term i < term j) →
    let m := j^2
    let b := term (m+1)
    let c := term (m+2)
    ∀ d e : ℕ, 0 < d → d < b → 0 < P m d → 0 < e → e < b → 0 < P m e →
      e + P m d + c ≠ 2*b

theorem reversal_involutive (s w : ℕ) :
    Function.Involutive (fun i : ℕ => if s ≤ i ∧ i < s + w then 2 * s + w - 1 - i else i) := by
  intro i
  by_cases h : s ≤ i ∧ i < s + w
  · have h' : s ≤ 2 * s + w - 1 - i ∧ 2 * s + w - 1 - i < s + w := by omega
    simp only [if_pos h, if_pos h']
    omega
  · simp only [if_neg h]

theorem state_bijective (n : ℕ) : Function.Bijective (state n) := by
  induction n with
  | zero => exact Function.bijective_id
  | succ n ih =>
    have eqv : state (n + 1) = state n ∘ (fun i =>
        if n + 2 ≤ i ∧ i < n + 2 + state n (address (n + 1))
        then 2 * (n + 2) + state n (address (n + 1)) - 1 - i else i) := by
      funext i
      by_cases h : n + 2 ≤ i ∧ i < n + 2 + state n (address (n + 1)) <;> simp [state, h]
    rw [eqv]
    exact ih.comp (reversal_involutive (n + 2) (state n (address (n + 1)))).bijective

theorem state_zero (n : ℕ) : state n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [state] using ih

theorem frozen (n i : ℕ) (h : i ≤ n) : state n (i + 1) = term i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases hi : i ≤ n
    · simpa [state, show ¬(n + 2 ≤ i + 1) by omega] using ih hi
    · have : i = n + 1 := by omega
      subst i
      rfl

theorem term_injective : Function.Injective term := by
  intro i j hij
  let n := max i j
  have eqv : state n (i + 1) = state n (j + 1) := by
    rw [frozen n i (le_max_left _ _), frozen n j (le_max_right _ _), hij]
  have := (state_bijective n).1 eqv
  omega

theorem term_pos (i : ℕ) : 0 < term i := by
  have h := (state_bijective i).1
  have hz := state_zero i
  change 0 < state i (i + 1)
  by_contra! hle
  have : i + 1 = 0 := h (by omega)
  omega

theorem address_le (l : ℕ) (hl : 0 < l) : address l ≤ l := by
  by_cases h : l ≤ 4
  · interval_cases l <;> norm_num [address, Nat.dist]
  · have hs : (4 * l).sqrt < l := Nat.sqrt_lt.mpr (by nlinarith)
    dsimp [address]
    omega

theorem address_valley_bound (m l : ℕ) (hl : l ≤ m * (m + 1)) :
    address l ≤ m + 1 ∧ l + address l ≤ m * (m + 1) + 2 := by
  let p := ((4 * l).sqrt + 1) / 2
  have hs : (4 * l).sqrt < 2 * m + 1 := Nat.sqrt_lt.mpr (by nlinarith)
  have hp : p ≤ m := by dsimp [p]; omega
  change p + 1 - Nat.dist (l - 1) (p ^ 2) ≤ m + 1 ∧
    l + (p + 1 - Nat.dist (l - 1) (p ^ 2)) ≤ m * (m + 1) + 2
  refine ⟨by omega, ?_⟩
  have hpp : p ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hp 2
  by_cases h : p ^ 2 ≤ l - 1
  · rw [Nat.dist_eq_sub_of_le_right h]
    have hb : p ^ 2 + p ≤ m * (m + 1) := by nlinarith
    omega
  · have hb : m ^ 2 + m = m * (m + 1) := by ring
    omega

theorem address_on_sweep (m j : ℕ) (hj : j < 2 * (m + 1)) :
    address (m * (m + 1) + j + 1) = min j (2 * (m + 1) - j) + 1 := by
  let l := m * (m + 1) + j + 1
  have hlo : 2 * m + 1 ≤ (4 * l).sqrt := Nat.le_sqrt.mpr (by dsimp [l]; nlinarith)
  have hhi : (4 * l).sqrt < 2 * m + 3 := Nat.sqrt_lt.mpr (by dsimp [l]; nlinarith)
  have hp : ((4 * l).sqrt + 1)/2 = m + 1 := by omega
  change ((4 * l).sqrt + 1)/2 + 1 - Nat.dist (l - 1) ((((4 * l).sqrt + 1)/2) ^ 2) = _
  rw [hp]
  have hbase : (m + 1) ^ 2 = m * (m + 1) + (m + 1) := by ring
  rw [hbase]
  dsimp [l]
  by_cases h : j ≤ m + 1
  · rw [Nat.dist_eq_sub_of_le (by omega), Nat.min_eq_left (by omega)]
    omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega), Nat.min_eq_right (by omega)]
    omega

theorem sweep_width (m j : ℕ) (hj : j < 2 * (m + 1)) :
    state (m * (m + 1) + j) (address (m * (m + 1) + j + 1)) = term (min j (2 * (m + 1) - j)) := by
  rw [address_on_sweep m j hj]
  apply frozen
  have := min_le_left j (2 * (m + 1) - j)
  omega

theorem tail_fixed (t b : ℕ)
    (h : ∀ l < t, l + 1 + state l (address (l + 1)) ≤ b) (i : ℕ) (hi : b < i) :
    state t i = i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hb := h t (by omega)
    have hout : ¬ i < t + 2 + state t (address (t + 1)) := by omega
    simpa [state, hout] using ih (fun l hl => h l (by omega))

theorem carry_one (z n d : ℕ) (hd : 0 < d) (hmiss : term (n + 1) ≠ z)
    (hpos : state n (n + 1 + d) = z) :
    let w := state n (address (n + 1))
    let r := if d ≤ w then w - d else d - 1
    0 < r ∧ state (n + 1) (n + 2 + r) = z := by
  let w := state n (address (n + 1))
  let r := if d ≤ w then w - d else d - 1
  change 0 < r ∧ state (n + 1) (n + 2 + r) = z
  have hnext : state (n + 1) (n + 2 + r) = z := by
    change (if n + 2 ≤ n + 2 + r ∧ n + 2 + r < n + 2 + w
      then state n (2 * (n + 2) + w - 1 - (n + 2 + r)) else state n (n + 2 + r)) = z
    by_cases hw : d ≤ w
    · have hr : r = w - d := if_pos hw
      rw [if_pos (by omega), show 2 * (n + 2) + w - 1 - (n + 2 + r) = n + 1 + d by omega]
      exact hpos
    · have hr : r = d - 1 := if_neg hw
      rw [if_neg (by omega), show n + 2 + r = n + 1 + d by omega]
      exact hpos
  refine ⟨?_, hnext⟩
  by_contra! h
  have hz : r = 0 := by omega
  rw [hz, Nat.add_zero] at hnext
  exact hmiss hnext

theorem limit_label {n b i : ℕ} (hi : i ≤ b)
    (ht : ∀ l < n, l + 1 + state l (address (l+1)) ≤ b) :
    state n i ≤ b := by
  by_contra! h
  have he := tail_fixed n b ht _ h
  have hh := (state_bijective n).1 he
  omega

theorem square {j : ℕ} (hj : 2 ≤ j) (hr : ∀ i < j, term i < term j) :
    term (j^2+1) = j^2+1+term j ∧
      (∀ i ≤ j^2, term i ≤ term (j^2+1)) ∧ term (j^2+2) < term (j^2+1) := by
  have w : state (j^2) (address (j^2+1)) = term j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have h := sweep_width k (k+1) (by omega)
    rw [show k*(k+1)+(k+1) = (k+1)^2 by ring,
      show min (k+1) (2*(k+1)-(k+1)) = k+1 by omega] at h
    exact h
  have w' : state (j^2+1) (address (j^2+1+1)) < term j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have h := sweep_width k (k+2) (by omega)
    rw [show k*(k+1)+(k+2) = (k+1)^2+1 by ring,
      show min (k+2) (2*(k+1)-(k+2)) = k by omega] at h
    exact h.trans_lt (hr k (by omega))
  have bound : ∀ l < j^2, l+1+state l (address (l+1)) ≤ j^2 + term j := by
    intro l hl
    have h := address_le (l+1) (by omega)
    have a := (address_valley_bound j (l+1) (by nlinarith)).1
    cases hx : address (l+1) with
    | zero => rw [state_zero];omega
    | succ i =>
      rw [frozen l i (by omega)]
      by_cases hh : i = j
      · rw [hh]; omega
      · have := hr i (by omega);omega
  have pos := term_pos j
  have ht : term (j^2+1) = j^2+1+term j := by
    change state (j^2+1) (j^2+1+1) = _
    rw [state]
    dsimp only
    rw [w, if_pos (by omega)]
    rw [show 2*(j^2+2)+term j-1-(j^2+1+1) = j^2+1+term j by omega]
    exact tail_fixed _ _ bound _ (by omega)
  refine ⟨ht, ?_, ?_⟩
  · intro i hi
    have h := limit_label (n:=i) (b:=j^2+term j) (i:=i+1) (by omega)
      (fun l hl => bound l (by omega))
    change term i ≤ _ at h
    omega
  · have h : ∀ l < j^2+2, l+1+state l (address (l+1)) ≤ j^2+1+term j := by
      intro l hl
      rcases lt_or_ge l (j^2) with h|h
      · have := bound l h;omega
      · rcases eq_or_lt_of_le h with rfl'|h'
        · rw [← rfl',w]
        · rw [show l = j^2+1 by omega];omega
    have p := hr 0 (by omega)
    have t := term_pos 0
    have hu := limit_label (i:=j^2+2+1) (by omega) h
    change term (j^2+2) ≤ _ at hu
    have hn := term_injective.ne (show j^2+2 ≠ j^2+1 by omega)
    omega

theorem records (N : ℕ) : ∃ j ≥ N, 2 ≤ j ∧ ∀ i < j, term i < term j := by
  induction N with
  | zero =>
    refine ⟨2, by omega, by omega, ?_⟩
    intro i hi
    interval_cases i <;> norm_num [term, state, address, Nat.dist]
  | succ N ih =>
    obtain ⟨j,hj,h2,hr⟩ := ih
    refine ⟨j^2+1, by nlinarith, by nlinarith, ?_⟩
    intro i hi
    have hu := (square h2 hr).2.1 i (by omega)
    exact lt_of_le_of_ne hu (term_injective.ne hi.ne)
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271865.main := by
  intro h₁ h₂
  let T (i d : ℕ) := if d = 0 then 0 else if d ≤ term i then term i - d else d-1
  let P : ℕ → ℕ → ℕ := Nat.rec (T 0) (fun i f => T (i+1) ∘ f ∘ T (i+1))
  have P0 : P 0 = T 0 := rfl
  have P1 (m : ℕ) : P (m+1) = T (m+1) ∘ P m ∘ T (m+1) := rfl
  let step (m d : ℕ) := T (m+2) (T (m+1) (P m d))

  let time (m : ℕ) := (m+1)^2+1

  let located (x n d : ℕ) := 0 < d ∧ state n (n+1+d) = x

  have single {x n d i : ℕ} (h : located x n d)
      (miss : ∀ j, term j ≠ x) (hi : state n (address (n+1)) = term i) :
      located x (n+1) (T i d) := by
    have a := carry_one x n d h.1 (miss _) h.2
    rw [hi] at a
    simpa only [located, T, if_neg (Nat.ne_of_gt h.1)] using a

  have cross {x t d : ℕ} (miss : ∀ j, term j ≠ x) (m : ℕ)
      (h : located x t d)
      (ha : ∀ j ≤ 2*m, state (t+j) (address (t+j+1)) = term (Nat.dist m j)) :
      located x (t+2*m+1) (P m d) := by
    induction m generalizing t d with
    | zero =>
      simpa [P0] using single h miss (by simpa [Nat.dist] using ha 0 (by omega) :
        state t (address (t+1)) = term 0)
    | succ m ih =>
      have h1 := single h miss (by simpa [Nat.dist] using ha 0 (by omega) :
        state t (address (t+1)) = term (m+1))
      have h2 := ih h1 (by
        intro j hj
        rw [show t+1+j = t+(j+1) by omega, ha (j+1) (by omega)]
        congr 1
        unfold Nat.dist
        omega)
      rw [show t+1+2*m+1 = t+2*(m+1) by omega] at h2
      have hl := ha (2*(m+1)) (by omega)
      rw [show Nat.dist (m+1) (2*(m+1)) = m+1 by unfold Nat.dist; omega] at hl
      rw [P1]; exact single h2 miss hl

  have width (m j : ℕ) (hj : j ≤ 2*m+2) :
      state (time m+j) (address (time m+j+1)) = term (Nat.dist m j) := by
    by_cases h : j < m
    · have a := sweep_width m (m+2+j) (by omega)
      rw [show m*(m+1)+(m+2+j) = time m+j by unfold time; ring,
          show min (m+2+j) (2*(m+1)-(m+2+j)) = Nat.dist m j by unfold Nat.dist; omega] at a
      exact a
    · have a := sweep_width (m+1) (j-m) (by omega)
      have ht : (m+1)*(m+1+1)+(j-m) = time m+j := by unfold time; nlinarith [Nat.sub_add_cancel (show m ≤ j by omega)]
      rw [ht, show min (j-m) (2*(m+1+1)-(j-m)) = Nat.dist m j by unfold Nat.dist; omega] at a
      exact a

  have move {x m d : ℕ} (miss : ∀ j, term j ≠ x) (h : located x (time m) d) :
      located x (time (m+1)) (step m d) := by
    have a := cross miss m h (fun j hj => width m j (by omega))
    have b := width m (2*m+1) (by omega)
    rw [show Nat.dist m (2*m+1) = m+1 by unfold Nat.dist; omega,
        show time m+(2*m+1) = time m+2*m+1 by omega] at b
    have c := width m (2*m+2) (by omega)
    rw [show Nat.dist m (2*m+2) = m+2 by unfold Nat.dist; omega,
        show time m+(2*m+2) = time m+2*m+1+1 by omega] at c
    rw [show time (m+1) = time m+2*m+1+1+1 by unfold time; ring]
    exact single (single a miss b) miss c

  let high (m : ℕ) := (∀ i ≤ m, term i ≤ term (m+1)) ∧ term (m+2) < term (m+1)

  have at_peak {x : ℕ} (miss : ∀ j, term j ≠ x) (hx : 0 < x)
      (m : ℕ) (hx' : x ≤ time m+1) (hm : high m) :
      ∃ d, located x (time m) d ∧ d < term (m+1) := by
    obtain ⟨i,hi⟩ := (state_bijective (time m)).2 x
    have hp : time m + 1 < i := by
      cases i with
      | zero => rw [state_zero] at hi; omega
      | succ i =>
        by_contra! h
        exact miss i ((frozen _ i (by omega : i ≤ time m)).symm.trans hi)
    have hc : i ≤ time m + term (m+1) := by
      by_contra! h
      have hu : state (time m) i = i := by
        apply tail_fixed _ _ _ _ h
        intro l hl
        have ha := address_le (l+1) (by omega)
        have hb := (address_valley_bound (m+1) (l+1)
          (by unfold time at hl; nlinarith)).1
        cases he : address (l+1) with
        | zero => rw [state_zero]; omega
        | succ j =>
          rw [frozen l j (by omega)]
          have hh : term j ≤ term (m+1) := by
            by_cases hj : j = m+1
            · rw [hj]
            · exact hm.1 j (by omega)
          omega
      omega
    refine ⟨i-(time m+1), ⟨by omega, ?_⟩, by omega⟩
    rwa [show time m+1+(i-(time m+1)) = i by omega]

  have zeroT (i : ℕ) : T i 0 = 0 := by simp [T]

  have zeroS (m : ℕ) : P m 0 = 0 := by
    induction m with
    | zero => rw [P0]; exact zeroT _
    | succ m ih => simp only [P1,Function.comp_apply,zeroT,ih]

  have Tlt {i d b : ℕ} (h : term i ≤ b) (hd : d < b) : T i d < b := by
    unfold T
    split_ifs <;> omega

  have Slt {m d b : ℕ} (h : ∀ i ≤ m, term i ≤ b) (hd : d < b) : P m d < b := by
    induction m generalizing d with
    | zero => rw [P0]; exact Tlt (h 0 le_rfl) hd
    | succ m ih =>
      have u := h (m+1) le_rfl
      rw [P1]; exact Tlt u (ih (fun i hi => h i (by omega)) (Tlt u hd))

  let live (m d : ℕ) := 0 < d ∧ d < term (m+1) ∧ 0 < P m d

  have need {m d : ℕ} (hm : high m) (hd : d < term (m+1))
      (h : 0 < step m d) (h' : 0 < step (m+1) (step m d)) :
      ∃ e, live m d ∧ live m e ∧
        ((e = P m d + 1 ∧ P m d + term (m+2) < term (m+1)) ∨ e + P m d + term (m+2) = 2*term (m+1)) := by
    have p : 0 < P m d := by
      by_contra! hh
      simp [step, Nat.eq_zero_of_le_zero hh,zeroT] at h
    have pd : 0 < d := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh,zeroS] at p
    have a := Slt hm.1 hd
    have b := Tlt hm.2.le (Tlt (le_refl _) a)
    change step m d < term (m+1) at b
    let e := T (m+1) (step m d)
    have he : e = term (m+1) - step m d := by simp [e,T,ne_of_gt h,b.le]
    have hel : 0 < P m e := by
      by_contra! hh
      unfold step at h'
      rw [P1] at h'
      change 0 < T (m+1+2) (T (m+1+1) (T (m+1) (P m e))) at h'
      simp [Nat.eq_zero_of_le_zero hh,zeroT] at h'
    refine ⟨e, ⟨pd,hd,p⟩, ⟨by omega, by omega, hel⟩, ?_⟩
    have hu : T (m+1) (P m d) = term (m+1) - P m d :=
      by simp [T,ne_of_gt p,a.le]
    unfold step at he h b
    rw [hu] at he h b
    unfold T at he h b
    split_ifs at he h b <;> omega
  obtain ⟨N,hN⟩ := h₁
  obtain ⟨K,hK⟩ := h₂
  refine ⟨term_injective, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨i,rfl⟩
    exact term_pos i
  · change 0 < x → ∃ j, term j = x
    intro hx
    by_contra! miss
    obtain ⟨j,hj,h2,hr⟩ := records (N+K+x)
    have ho : high (j^2) := (square h2 hr).2
    obtain ⟨d,hd,hb⟩ := at_peak miss hx (j^2) (by unfold time; nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) j]) ho
    have hu := move miss hd
    obtain ⟨e,⟨p,q,r⟩,⟨s,t,u⟩,v⟩ := need ho hb hu.1 (move miss hu).1
    rcases v with ⟨he,hc⟩ | he
    · exact hN j (by omega) hr d e p q r s t u hc he
    · exact hK j (by omega) hr d e p q r s t u he

end OMA.R_oeis_a271865_R2
