import OMAStatements.S_mo_221344
import Mathlib

namespace OMA.Aux221344

open Filter
open scoped Topology

def zeros (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => zeros a n + if a n then 0 else 1

def overlay (a b : ℕ → Bool) (n : ℕ) : Bool :=
  if a n then true else b (zeros a n)

def carry (a : ℕ → Bool) (n : ℕ) : Bool :=
  if ∀ i ∈ Finset.range n, a i = true then !(a n) else a n

def frequency (a : ℕ → Bool) (d : ℝ) : Prop :=
  Tendsto (zeros a) atTop atTop ∧
    Tendsto (fun n : ℕ => (zeros a n : ℝ)/n) atTop (𝓝 d)

theorem zeros_overlay (a b : ℕ → Bool) (n : ℕ) :
    zeros (overlay a b) n = zeros b (zeros a n) := by
  induction n with
  | zero => rfl
  | succ n ih => cases h : a n <;> simp [zeros,overlay,h,ih]

theorem frequency_overlay {a b : ℕ → Bool} {d e : ℝ}
    (ha : frequency a d) (hb : frequency b e) : frequency (overlay a b) (e*d) := by
  have he : zeros (overlay a b) = zeros b ∘ zeros a := funext (zeros_overlay a b)
  refine ⟨he ▸ hb.1.comp ha.1, ?_⟩
  apply ((hb.2.comp ha.1).mul ha.2).congr'
  filter_upwards [ha.1.eventually (eventually_ge_atTop 1)] with n hn
  change (zeros b (zeros a n) : ℝ) / (zeros a n) * ((zeros a n : ℝ)/n) = _
  rw [zeros_overlay]
  have hn' : (zeros a n : ℝ) ≠ 0 := by exact_mod_cast (by omega : zeros a n ≠ 0)
  field_simp

theorem frequency_edits {a b : ℕ → Bool} {d : ℝ} (ha : frequency a d)
    {k : ℕ} (he : ∀ n ≥ k, a n = b n) : frequency b d := by
  have hc (n : ℕ) (hn : k ≤ n) : zeros b n + zeros a k = zeros a n + zeros b k := by
    induction n,hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      simp only [zeros,he n hn]
      omega
  constructor
  · refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [ha.1.eventually (eventually_ge_atTop (c + zeros a k)), eventually_ge_atTop k]
      with n hn hn'
    have := hc n hn'
    omega
  · let C := (zeros b k : ℝ) - zeros a k
    have h := ha.2.add (tendsto_const_div_atTop_nhds_zero_nat C)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    have hcast : (zeros b n : ℝ) + zeros a k = zeros a n + zeros b k := by exact_mod_cast hc n hn
    dsimp [C]
    rw [← add_div]
    congr 1
    linarith

theorem frequency_carry {a : ℕ → Bool} {d : ℝ} (ha : frequency a d) :
    frequency (carry a) d := by
  have hex : ∃ k, a k = false := by
    by_contra! hn
    have hz (n : ℕ) : zeros a n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [zeros,ih,hn n]
    obtain ⟨n,hn'⟩ := (ha.1.eventually (eventually_ge_atTop 1)).exists
    simp [hz] at hn'
  obtain ⟨k,hk⟩ := hex
  apply frequency_edits ha (k := k+1)
  intro n hn
  have hno : ¬ ∀ i ∈ Finset.range n, a i = true := fun hh => by
    have ht := hh k (Finset.mem_range.mpr (by omega))
    simp_all
  simp only [carry, if_neg hno]

def operation (a b : ℕ → Bool) := overlay (carry a) b

theorem fails_for_balanced_streams {a b c : ℕ → Bool} (ha : frequency a (1/2))
    (hb : frequency b (1/2)) (hc : frequency c (1/2)) :
    operation a (operation b c) ≠ operation (operation a b) (operation a c) := by
  intro he
  have ab := frequency_overlay (frequency_carry ha) hb
  have ac := frequency_overlay (frequency_carry ha) hc
  have bc := frequency_overlay (frequency_carry hb) hc
  have hl := (frequency_overlay (frequency_carry ha) bc).2
  have hr := (frequency_overlay (frequency_carry ab) ac).2
  change Tendsto (fun n : ℕ => (zeros (operation a (operation b c)) n : ℝ)/n) _ _ at hl
  rw [he] at hl
  have con := tendsto_nhds_unique hl hr
  norm_num at con

open OMA.S_mo_221344

def period : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, x =>
    let p := period n (x % 2^n)
    if 2^n ≤ x then p else 2*p

def entry : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, j =>
    let p := period n (x % 2^n)
    entry n (x % 2^n) j + if 2^n ≤ x ∨ p ≤ j % (2*p) then 2^n else 0

private theorem per_pos (n x : ℕ) : 0 < period n x := by
  induction n generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [period]
    split <;> specialize ih (x % 2^n) <;> omega

private theorem per_dvd (n x : ℕ) : period n x ∣ 2^n := by
  induction n generalizing x with
  | zero => exact dvd_refl 1
  | succ n ih =>
    simp only [period,pow_succ']
    split
    · exact dvd_mul_of_dvd_right (ih _) _
    · exact Nat.mul_dvd_mul_left 2 (ih _)

private theorem per_dvd_half (n x : ℕ) (hx : 0 < x) (hx' : x < 2^(n+1)) :
    period (n+1) x ∣ 2^n := by
  induction n generalizing x with
  | zero => have : x=1 := by norm_num at hx'; omega
            subst x; decide
  | succ n ih =>
    rw [period]
    split_ifs with h
    · exact per_dvd _ _
    · rw [Nat.mod_eq_of_lt (by omega),pow_succ']
      exact Nat.mul_dvd_mul_left 2 (ih _ hx (by omega))

private theorem entry_lt (n x j : ℕ) : entry n x j < 2^n := by
  induction n generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [entry,pow_succ']
    have := ih (x%2^n)
    split_ifs <;> omega

private theorem entry_congr (n x : ℕ) {i j : ℕ} (h : i ≡ j [MOD period n x]) :
    entry n x i = entry n x j := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [period] at h
    simp only [entry]
    by_cases hu : 2^n ≤ x
    · simp only [hu,if_true,true_or] at h ⊢
      rw [ih _ h]
    · simp only [hu,if_false,false_or] at h ⊢
      rw [ih _ (h.of_dvd (dvd_mul_left ..)),show i % (2*period n (x%2^n)) = _ from h]

private theorem entry_zero_index (n x : ℕ) (hx : x < 2^n) : entry n x 0 = x := by
  induction n generalizing x with
  | zero => simp [entry]; omega
  | succ n ih =>
    rw [entry, ih _ (Nat.mod_lt _ (by positivity))]
    simp only [Nat.zero_mod,not_le.mpr (per_pos ..),or_false]
    have hp : 0 < 2^n := by positivity
    rw [pow_succ'] at hx
    by_cases h : 2^n ≤ x
    · rw [if_pos h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp [h,Nat.mod_eq_of_lt (by omega : x < 2^n)]

private theorem per_zero (n : ℕ) : period n 0 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [period,ih,pow_succ']

private theorem small_rem {j p : ℕ} (hp : 0 < p) :
    j % p = if p ≤ j % (2*p) then j % (2*p) - p else j % (2*p) := by
  have h1 : j % (2*p) % p = j % p := Nat.mod_mod_of_dvd j (dvd_mul_left ..)
  have h2 := Nat.mod_lt j (by omega : 0 < 2*p)
  rw [← h1]
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem entry_mask_zero (n j : ℕ) : entry n 0 j = j % (2^n) := by
  induction n with
  | zero => simp [entry,Nat.mod_one]
  | succ n ih =>
    have h : 0 < 2^n := by positivity
    simp only [entry, Nat.zero_mod, per_zero, ih, not_le.mpr h, false_or, pow_succ']
    rw [small_rem (j := j) h]
    split_ifs <;> omega

private theorem entry_last (n x j : ℕ) :
    entry n x j + 1 = 2^n ↔ j % period n x + 1 = period n x := by
  induction n generalizing x with
  | zero => simp [entry,period,Nat.mod_one]
  | succ n ih =>
    set p := period n (x%2^n)
    have hp : 0 < p := per_pos .. 
    have hmax := entry_lt n (x%2^n) j
    have hl := ih (x%2^n)
    change entry n (x%2^n) j + 1 = 2^n ↔ j%p + 1 = p at hl
    simp only [entry,period,pow_succ']
    change (entry n (x%2^n) j + (if 2^n ≤ x ∨ p ≤ j % (2*p) then 2^n else 0))+1 = 2*2^n ↔ j % (if 2^n ≤ x then p else 2*p)+1 = (if 2^n ≤ x then p else 2*p)
    by_cases hx : 2^n ≤ x
    · simp [hx]; omega
    · simp only [hx,false_or,if_false]
      rw [small_rem (j := j) hp] at hl
      have ht := Nat.mod_lt j (by omega : 0 < 2*p)
      split_ifs at hl ⊢ <;> omega

private theorem next_high {v h p j : ℕ} (hp : 0 < p) (hv : v < h)
    (hl : v+1=h ↔ j%p+1=p) :
    ((v + (if p ≤ j%(2*p) then h else 0) + 1 = 2*h) ∨
      v + (if p ≤ j%(2*p) then h else 0) + 1 < h) ↔
      ¬ p ≤ (j+1)%(2*p) := by
  have hlt := Nat.mod_lt j (by omega : 0 < 2*p)
  have hr : (j+1)%(2*p) = if j%(2*p)+1 = 2*p then 0 else j%(2*p)+1 := by
    rw [← Nat.mod_add_mod j (2*p) 1]
    split_ifs with hx
    · simp [hx]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [small_rem (j := j) hp] at hl
  rw [hr]
  split_ifs at hl ⊢ <;> omega

private theorem subtract_period {p h y : ℕ} (hd : p ∣ h) (hy : h < y) :
    y-h-1 ≡ y-1 [MOD p] := by
  have he : y-1 = (y-h-1)+h := by omega
  rw [he]
  change _ % p = _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

theorem table_entry (n x y : ℕ) (hx₀ : 0 < x) (hx : x ≤ 2^n)
    (hy₀ : 0 < y) (hy : y ≤ 2^n) :
    fakeTable n x y = entry n (x % 2^n) (y-1) + 1 := by
  induction n generalizing x y with
  | zero => simp [fakeTable,entry]
  | succ n ih =>
    let h := 2^n
    have hh : 0 < h := by dsimp [h]; positivity
    have h2 : 2^(n+1) = 2*h := pow_succ' 2 n
    rw [h2] at hx hy ⊢
    induction y using Nat.strong_induction_on with
    | h y ihy =>
      rw [fakeTable]
      change (if x=2*h then y else if y≤1 then x+1 else if h<x then _ else if h<y then _ else _) = _
      by_cases xe : x=2*h
      · rw [if_pos xe, xe,Nat.mod_self, entry_mask_zero,h2,Nat.mod_eq_of_lt (by omega)]
        omega
      rw [if_neg xe]
      have xlt : x < 2*h := by omega
      rw [Nat.mod_eq_of_lt xlt]
      by_cases ye : y ≤ 1
      · have : y=1 := by omega
        rw [if_pos ye, this]; simp only [Nat.sub_self]
        rw [entry_zero_index _ _ (h2 ▸ xlt)]
      rw [if_neg ye]
      by_cases xh : h < x
      · rw [if_pos xh]
        have xsub : x-h<h := by omega
        have xm : x%h=x-h := by rw [Nat.mod_eq_sub_mod xh.le, Nat.mod_eq_of_lt xsub]
        let t := if h < y then y-h else y
        have ht : 0<t ∧ t≤h := by dsimp [t]; split <;> omega
        have hrec :=  ih (x-h) t (by omega) (by omega) ht.1 ht.2
        change fakeTable n (x-h) t + h = _
        rw [hrec, Nat.mod_eq_of_lt xsub, entry]
        change entry n (x-h) (t-1) + 1+h = entry n (x%h) (y-1) +
          (if h≤x ∨ _ then h else 0) + 1
        rw [if_pos (Or.inl xh.le),xm]
        have he : entry n (x-h) (t-1) = entry n (x-h) (y-1) := by
          dsimp [t]; split_ifs with yy
          · apply entry_congr
            exact subtract_period (per_dvd n (x-h)) yy
          · rfl
        omega
      rw [if_neg xh]
      by_cases yh : h < y
      · rw [if_pos yh]
        have ht := ihy (y-h) (by omega) (by omega) (by omega)
        rw [ht,Nat.mod_eq_of_lt xlt]
        congr 1
        exact entry_congr _ _ (subtract_period (per_dvd_half n x hx₀ (h2 ▸ xlt)) yh)
      rw [if_neg yh]
      have ht := ihy (y-1) (by omega) (by omega) (by omega)
      have hl := ih x y hx₀ (by omega) hy₀ (by omega)
      rw [Nat.mod_eq_of_lt xlt] at ht
      change (if fakeTable (n+1) x (y-1) = 2*h ∨ fakeTable (n+1) x (y-1) < h
        then fakeTable n x y else fakeTable n x y + h) = _
      rw [ht,hl]
      let j := y-1-1
      have hj : y-1=j+1 := by dsimp [j]; omega
      change (if entry (n+1) x j + 1=2*h ∨ entry (n+1) x j+1<h then _ else _) = _
      rw [entry,entry]
      change (if (entry n (x%h) j + (if h≤x ∨ _ then h else 0))+1=2*h ∨
        (entry n (x%h) j + (if h≤x ∨ _ then h else 0))+1<h then
        entry n (x%h) (y-1)+1 else entry n (x%h) (y-1)+1+h) =
        entry n (x%h) (y-1) + (if h≤x ∨ _ then h else 0)+1
      by_cases he : h≤x
      · have xe' : x=h := by omega
        rw [xe',Nat.mod_self,entry_mask_zero, entry_mask_zero]
        simp only [le_rfl,true_or,if_true]
        have hjb : j < h := by dsimp [j]; omega
        rw [Nat.mod_eq_of_lt hjb]
        split_ifs <;> dsimp [j] at * <;> omega
      · simp only [he,false_or,hj]
        have hn := next_high (per_pos n (x%h)) (entry_lt n (x%h) j) (entry_last n (x%h) j)
        dsimp only [h] at hn ⊢
        by_cases high : period n (x % 2^n) ≤ (j+1) % (2 * period n (x % 2^n))
        · rw [if_neg (fun eq => (hn.mp eq) high), if_pos high]; omega
        · rw [if_pos (hn.mpr high), if_neg high]
def word (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => word s n + if s n then 2^n else 0

private theorem prefix_lt (s : ℕ → Bool) (n : ℕ) : word s n < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => cases hb : s n <;> simp [word,hb,pow_succ'] <;> omega

private theorem prefix_mod_one (s : ℕ → Bool) (n : ℕ) :
    word s (n+1) % 2^n = word s n := by
  cases hb : s n <;> simp [word,hb,Nat.mod_eq_of_lt (prefix_lt ..)]

private theorem prefix_mod {k n : ℕ} (hk : k ≤ n) (s : ℕ → Bool) :
    word s n % 2^k = word s k := by
  induction n,hk using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (prefix_lt ..)
  | succ n hn ih =>
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hn), prefix_mod_one,ih]

private theorem high_bit {k n : ℕ} (hk : k<n) (s : ℕ → Bool) :
    2^k ≤ word s n % (2*2^k) ↔ s k = true := by
  rw [← pow_succ',prefix_mod hk]
  have h := prefix_lt s k
  cases hb : s k <;> simp [word,hb] <;> omega

private theorem per_prefix (s : ℕ → Bool) (n : ℕ) :
    period n (word s n) = 2^(zeros s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [period, prefix_mod_one,ih]
    have ht := prefix_lt s n
    cases h : s n <;> simp [word,h,zeros,pow_succ',Nat.not_le.mpr ht]

private theorem zeros_le (s : ℕ → Bool) (n : ℕ) : zeros s n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => cases h : s n <;> simp [zeros,h] <;> omega

theorem entry_overlay (a b : ℕ → Bool) (n m : ℕ) (hn : n ≤ m) :
    entry n (word a n) (word b m) = word (overlay a b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [entry,prefix_mod_one,per_prefix,ih (by omega)]
    have ht := prefix_lt a n
    have hz := high_bit (show zeros a n < m from lt_of_le_of_lt (zeros_le ..) hn) b
    cases ha : a n <;> cases hb : b (zeros a n) <;> simp_all [word,overlay]

private theorem prefix_full (s : ℕ → Bool) (n : ℕ) :
    word s n + 1 = 2^n ↔ ∀ i ∈ Finset.range n, s i = true := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [Finset.range_add_one,Finset.forall_mem_insert,← ih]
    have ht := prefix_lt s n
    cases hb : s n <;> simp [word,hb,pow_succ'] <;> omega

theorem prefix_carry (s : ℕ → Bool) (n : ℕ) :
    word (carry s) n = (word s n+1) % 2^n := by
  induction n with
  | zero => simp [word,Nat.mod_one]
  | succ n ih =>
    have hb := prefix_lt s n
    have hp : 0 < 2^n := by positivity
    rw [word,ih,carry,word,pow_succ']
    by_cases h : word s n + 1 = 2^n
    · rw [if_pos ((prefix_full s n).mp h),h,Nat.mod_self]
      cases he : s n <;> simp [he] <;>
        first | rw [show word s n + 2^n + 1 = 2*2^n by omega, Nat.mod_self] |
          rw [h,Nat.mod_eq_of_lt (by omega)]
    · have hl : word s n + 1 < 2^n := by omega
      rw [if_neg (fun hh => h ((prefix_full s n).mpr hh)),Nat.mod_eq_of_lt hl]
      cases he : s n <;> simp [he,Nat.mod_eq_of_lt (by omega : word s n+1<2*2^n),
        Nat.mod_eq_of_lt (by omega : word s n+2^n+1<2*2^n)] <;> omega

theorem table_prefix (a b : ℕ → Bool) (n : ℕ) :
    fakeTable n (word a n+1) (word b n+1) = word (operation a b) n+1 := by
  rw [table_entry _ _ _ (by omega) (prefix_lt ..) (by omega) (prefix_lt ..)]
  change entry n ((word a n+1)%2^n) (word b n) + 1 = _
  rw [← prefix_carry, entry_overlay _ _ _ _ (le_refl _)]; rfl

private theorem prefix_ext {a b : ℕ → Bool} (he : ∀ n, word a n = word b n) : a = b := by
  funext i
  have hs := he (i+1)
  have hi := he i
  have hp : 0 < 2^i := by positivity
  cases h : a i <;> cases h' : b i <;> simp_all [word]

theorem eventual_failure {a b c : ℕ → Bool} (ha : frequency a (1/2))
    (hb : frequency b (1/2)) (hc : frequency c (1/2)) :
    ∀ᶠ n in atTop, let f := fakeTable n; let x := word a n+1; let y := word b n+1
      let z := word c n+1; f x (f y z) ≠ f (f x y) (f x z) := by
  obtain ⟨k,hk⟩ : ∃ k, word (operation a (operation b c)) k ≠
      word (operation (operation a b) (operation a c)) k := by
    by_contra! h
    exact fails_for_balanced_streams ha hb hc (prefix_ext h)
  filter_upwards [eventually_ge_atTop k] with n hn
  dsimp only
  simp only [table_prefix]
  intro h
  have hh := congrArg (· % 2^k) (Nat.succ.inj h)
  exact hk (by simpa only [prefix_mod hn] using hh)
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable abbrev coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
noncomputable abbrev toss : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => coin)

private theorem mass_coin (b : Bool) : coin {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [coin,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]; norm_num

theorem ae_balanced : ∀ᵐ a ∂toss, frequency a (1/2) := by
  let f : Bool → ℝ := fun b => if b then 0 else 1
  let X : ℕ → (ℕ → Bool) → ℝ := fun i s => f (s i)
  have hf : Measurable f := measurable_of_countable f
  have hi : Integrable f coin := Integrable.of_finite
  have law (i : ℕ) : IdentDistrib (X i) f toss coin := by
    have me := measurePreserving_eval_infinitePi (fun _ : ℕ => coin) i
    exact (show IdentDistrib (fun s : ℕ → Bool => s i) id toss coin from
      ⟨me.measurable.aemeasurable, aemeasurable_id,by rw [me.map_eq,Measure.map_id]⟩).comp hf
  have ind : iIndepFun X toss := iIndepFun_infinitePi (fun _ => hf)
  have h := strong_law_ae_real X ((law 0).integrable_iff.mpr hi)
    (fun i j hij => ind.indepFun hij) (fun i => (law i).trans (law 0).symm)
  have hm : (∫ s, X 0 s ∂toss) = 1/2 := by
    rw [(law 0).integral_eq,integral_fintype hi]
    simp [f,Fintype.sum_bool,measureReal_def,mass_coin,ENNReal.toReal_inv]
    <;> norm_num
  rw [hm] at h
  filter_upwards [h] with a ha
  have hs (n : ℕ) : ∑ i ∈ Finset.range n, X i a = (zeros a n : ℝ) := by
    induction n with
    | zero => simp [zeros]
    | succ n ih => cases hb : a n <;> simp [Finset.sum_range_succ,ih,X,f,zeros,hb]
  simp_rw [hs] at ha
  refine ⟨tendsto_atTop.mpr (fun k => ?_),ha⟩
  filter_upwards [ha.eventually (lt_mem_nhds (show (1:ℝ)/4<1/2 by norm_num)),
    eventually_ge_atTop (4*k+1)] with n hr hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hk : (4:ℝ)*k+1≤n := by exact_mod_cast hn
  have hr' := (lt_div_iff₀ hn').mp hr
  exact_mod_cast (show (k:ℝ)≤zeros a n by linarith)

private theorem word_bits (j n : ℕ) :
    word (fun k => decide (2^k ≤ j%(2*2^k))) n = j % 2^n := by
  induction n with
  | zero => simp [word,Nat.mod_one]
  | succ n ih =>
    have h : 0<2^n := by positivity
    rw [word,ih,pow_succ',small_rem (j:=j) h]
    by_cases hx : 2^n ≤ j%(2*2^n) <;> simp [hx] <;> omega

private theorem eq_word_iff (a b : ℕ → Bool) (n : ℕ) :
    word a n = word b n ↔ ∀ i ∈ Finset.range n, a i = b i := by
  constructor
  · intro he i hi
    have h := (high_bit (Finset.mem_range.mp hi) a).symm.trans
      (he ▸ (high_bit (Finset.mem_range.mp hi) b))
    cases hb : a i <;> cases hc : b i <;> simp_all
  · induction n with
    | zero => simp [word]
    | succ n ih =>
      intro h
      rw [Finset.range_add_one,Finset.forall_mem_insert] at h
      simp only [word,h.1,ih h.2]

private theorem word_mass (n j : ℕ) (hj : j<2^n) :
    toss {a | word a n = j} = (2 : ℝ≥0∞)⁻¹ ^ n := by
  let b := fun k => decide (2^k ≤ j%(2*2^k))
  have hb : word b n = j := (word_bits ..).trans (Nat.mod_eq_of_lt hj)
  have he : {a | word a n = j} = Set.pi (Finset.range n : Set ℕ) (fun i => ({b i} : Set Bool)) := by
    ext a
    change word a n = j ↔ ∀ i ∈ Finset.range n, a i = b i
    rw [← hb,eq_word_iff]
  rw [he, toss,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [mass_coin]

private theorem word_measurable (n : ℕ) : Measurable (fun a => word a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    apply ih.add
    exact (measurable_of_countable (fun b : Bool => if b then 2^n else 0)).comp (measurable_pi_apply n)

abbrev Streams := (ℕ → Bool) × (ℕ → Bool) × (ℕ → Bool)
noncomputable abbrev three : Measure Streams := toss.prod (toss.prod toss)

def labels (n : ℕ) (s : Streams) : ℕ × ℕ × ℕ :=
  (word s.1 n + 1, word s.2.1 n + 1, word s.2.2 n + 1)

def hits (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let e := Finset.Icc 1 (2^n)
  (e.product (e.product e)).filter fun t =>
    fakeTable n t.1 (fakeTable n t.2.1 t.2.2) =
      fakeTable n (fakeTable n t.1 t.2.1) (fakeTable n t.1 t.2.2)

def event (n : ℕ) : Set Streams := labels n ⁻¹' (hits n : Set _)

private theorem mem_event (n : ℕ) (s : Streams) : s ∈ event n ↔
    word (operation s.1 (operation s.2.1 s.2.2)) n =
    word (operation (operation s.1 s.2.1) (operation s.1 s.2.2)) n := by
  have ha := prefix_lt s.1 n
  have hb := prefix_lt s.2.1 n
  have hc := prefix_lt s.2.2 n
  simp [event,labels,hits,Finset.mem_Icc,ha,hb,hc,table_prefix]

private theorem measurable_labels (n : ℕ) : Measurable (labels n) := by
  have h := (word_measurable n).add_const 1
  exact (h.comp measurable_fst).prodMk ((h.comp (measurable_fst.comp measurable_snd)).prodMk
    (h.comp (measurable_snd.comp measurable_snd)))

private theorem label_mass (n k : ℕ) (hk : k ∈ Finset.Icc 1 (2^n)) :
    toss {a | word a n + 1 = k} = (2 : ℝ≥0∞)⁻¹^n := by
  have hh := Finset.mem_Icc.mp hk
  have he : {a | word a n+1=k} = {a | word a n=k-1} := by
    ext a; change _ = _ ↔ _ = _; omega
  rw [he,word_mass _ _ (by omega)]

private theorem mass_event (n : ℕ) : three (event n) = (count n : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹^n := by
  rw [event,← sum_measure_preimage_singleton (hits n)
    (fun t _ => (measurable_labels n) (measurableSet_singleton t))]
  have single (t : ℕ × ℕ × ℕ) (ht : t ∈ hits n) :
      three (labels n ⁻¹' {t}) = (8 : ℝ≥0∞)⁻¹^n := by
    have hh := (Finset.mem_filter.mp ht).1
    have ha := (Finset.mem_product.mp hh).1
    obtain ⟨hb,hc⟩ := Finset.mem_product.mp (Finset.mem_product.mp hh).2
    have he : labels n ⁻¹' {t} = {a | word a n+1=t.1} ×ˢ
        ({b | word b n+1=t.2.1} ×ˢ {c | word c n+1=t.2.2}) := by
      ext s
      simp [labels,Prod.ext_iff]
    rw [he,three,Measure.prod_prod,Measure.prod_prod,label_mass _ _ ha,label_mass _ _ hb,
      label_mass _ _ hc,← mul_pow,← mul_pow]
    congr 1
    rw [← ENNReal.mul_inv (by norm_num) (by norm_num),← ENNReal.mul_inv (by norm_num) (by norm_num)] <;> norm_num
  rw [Finset.sum_congr rfl single, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem limit_density : Tendsto density atTop (𝓝 0) := by
  have ant : Antitone event := by
    intro i j hij s hs
    rw [mem_event] at hs ⊢
    have ht := congrArg (· % 2^i) hs
    exact (prefix_mod hij _).symm.trans (ht.trans (prefix_mod hij _))
  have mev (i : ℕ) : MeasurableSet (event i) :=
    (measurable_labels i) ((hits i).finite_toSet.measurableSet)
  have null : three (⋂ i, event i) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have ha : ∀ᵐ s ∂three, frequency s.1 (1/2) :=
      Measure.quasiMeasurePreserving_fst.ae ae_balanced
    have hb : ∀ᵐ s ∂(toss.prod toss), frequency s.1 (1/2) :=
      Measure.quasiMeasurePreserving_fst.ae ae_balanced
    have hc : ∀ᵐ s ∂(toss.prod toss), frequency s.2 (1/2) :=
      Measure.quasiMeasurePreserving_snd.ae ae_balanced
    have hbc : ∀ᵐ s ∂three, frequency s.2.1 (1/2) ∧ frequency s.2.2 (1/2) :=
      Measure.quasiMeasurePreserving_snd.ae (hb.and hc)
    filter_upwards [ha,hbc] with s h₁ h₂
    change s ∉ ⋂ i, event i
    intro hs
    exact fails_for_balanced_streams h₁ h₂.1 h₂.2
      (prefix_ext fun i => (mem_event i s).mp (Set.mem_iInter.mp hs i))
  have lim := tendsto_measure_iInter_atTop (μ := three) (fun i => (mev i).nullMeasurableSet)
    ant ⟨0,measure_ne_top _ _⟩
  rw [null] at lim
  have hr := (ENNReal.tendsto_toReal (a:=0) (by simp)).comp lim
  change Tendsto (fun n => (count n : ℝ) / 8^n) atTop (𝓝 0)
  simpa [Function.comp_def,mass_event,div_eq_mul_inv] using hr

end OMA.Aux221344

theorem OMA.solution : type_of% @OMA.S_mo_221344.main := by
  exact OMA.Aux221344.limit_density

