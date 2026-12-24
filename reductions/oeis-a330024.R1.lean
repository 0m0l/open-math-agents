import OMAStatements.S_oeis_a330024
import Mathlib

-- Reduction oeis-a330024.R1
-- Credit: @para1lel
/-!
How rarely can one digit occur in powers of two?

For N = 4·10^(6k), `few_digits` bounds the exceptional count on every interval
of N exponents by 40k+4 + 92·(2200·1000^m)²·353000^k. This is unconditional
for all ten digits, with exponent log₁₀(353000)/6 < 0.925 for fixed m.
`few_logarithmic` allows m = ⌊k/100⌋ and gives exponent below 0.938.

The low 6k+1 places are fixed along each row of step 4·5^(6k). The next 4k
places stay in one residue class modulo 2^(4k) and move affinely modulo
5^(4k). A finite table bounds the number of permitted words in each class.
Grouping the rows by the second class also restricts the first word. This
bounds slope multiplicities for the Fourier estimate adapted from my A373116
reduction (#293322). The order lemma is copied from the LTS Wiki source below.

H1 and H2 concern two subsequent, much longer blocks. Together they bound a
sum of products by six times the number of surviving rows and positions. One
exceptional exponent alone would exceed that bound for large k. This final
step is conditional, whereas neither counting theorem requires H1 or H2.
-/
namespace OMA.R_oeis_a330024_R1
open Finset OMA.S_oeis_a330024

open Filter

/-- A first moment estimate on two further blocks, conditional on at most
⌊k/100⌋ appearances among the last 10k+1 digits. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ a q : ℕ, a ≤ 9 → 1 ≤ q → q < 1000000 →
    let L := 4*1000000^k
    let d := 10*k+1
    let w := 200*k
    let X := fun j => 2^(q*L+j)
    let C := fun t b j => ((range b).filter fun i => X j/10^(t+i)%10 = a).card
    let S := (range L).filter fun j => C 0 d j ≤ k/100
    let W := fun t j => (720:ℝ)^k / 2^(C t w j)
    ∑ j ∈ S, (W d j + W (d+w) j) ≤ 2*(S.card:ℝ)

/-- A one-sided estimate for the centered product, on the same set of indices.
No individual lower bound on digit counts in either block is required. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ a q : ℕ, a ≤ 9 → 1 ≤ q → q < 1000000 →
    let L := 4*1000000^k
    let d := 10*k+1
    let w := 200*k
    let X := fun j => 2^(q*L+j)
    let C := fun t b j => ((range b).filter fun i => X j/10^(t+i)%10 = a).card
    let S := (range L).filter fun j => C 0 d j ≤ k/100
    let W := fun t j => (720:ℝ)^k / 2^(C t w j)
    ∑ j ∈ S, (W d j - 1) * (W (d+w) j - 1) ≤ 4*(S.card:ℝ)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1a95a3432664fc7291f34d8799f1355cb397efe9/proofs/oeis-a113023.lean#L10-L44 (via LTS Wiki)
lemma two_generator (s : ℕ) :
    orderOf (2 : ZMod (5 ^ (s + 1))) = 4 * 5 ^ s := by
  let M := 5 ^ (s + 1)
  let x : ZMod M := 2
  let u := ZMod.unitOfCoprime 2 ((by decide : Nat.Coprime 2 5).pow_right (s+1))
  have hu : orderOf u = orderOf x := by
    rw [← orderOf_injective _ Units.coeHom_injective u]
    simp [u, x, M, Units.coeHom_apply, ZMod.coe_unitOfCoprime]
  have hcard : Nat.card (ZMod M)ˣ = 4 * 5 ^ s := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    simp [M, Nat.totient_prime_pow_succ (by decide : Nat.Prime 5), Nat.mul_comm]
  have hd : orderOf x ∣ 4 * 5 ^ s := by
    rw [← hcard, ← hu]
    exact orderOf_dvd_natCard u
  have hp : orderOf (x ^ 4) = 5 ^ s := by
    have h := ZMod.orderOf_one_add_mul_prime (p := 5) (by decide) (by decide)
      3 (by decide) s
    convert h using 2 <;> norm_num [x, M]
  have hpow : 5 ^ s ∣ orderOf x := hp ▸ orderOf_pow_dvd (x := x) 4
  have hf : (4 : ℕ) ∣ orderOf x := by
    have hdvd : 5 ∣ M := dvd_pow_self 5 (by omega : s + 1 ≠ 0)
    let f : ZMod M →+* ZMod 5 := ZMod.castHom hdvd _
    have hfour : orderOf (2 : ZMod 5) = 4 := by
      apply (orderOf_eq_iff (by decide)).2
      constructor
      · decide
      · intro k hk hk0
        interval_cases k <;> decide
    have h := orderOf_map_dvd f.toMonoidHom x
    rw [show f.toMonoidHom x = (2 : ZMod 5) by
      change f 2 = 2
      rw [show (2 : ZMod M) = 1 + 1 by ring, map_add, map_one]
      norm_num] at h
    rwa [hfour] at h
  exact Nat.dvd_antisymm hd (((by decide : Nat.Coprime 4 5).pow_right s).mul_dvd_of_dvd_of_dvd hf hpow)
private def weights : ℕ := 3608003054952848249353032486495963291201447862293147412806019385343140944129843788708370100792025882230907734240161783873888519544304843895320449667453201856602904231382485145759790345838933240867619667554586162256985077539515475812354618812766406976821742095675842397457480071612346429338500276028054344096995188721889513997073262670110673566397649722660218269971983534590721770713796582408060734751736054489461030169186870696947906955496065604429284122478739904409061567413503664471943304048624494702703817245604075978114348661616603195042938220467093100997289668280712770303992902866870594749948666943933261278323148340161795120784214092367510131341942026077323158312214650209651036952521108574848513416588368634220889203513856580998981988173836913064512352256743170623202757293877962518857891798927229363007384787517513313679802771890868581961197242754415749327565547607997166619613921672549200015664572428647013392357499098588703438335210553739153617712350734367418315756455270349758301438252182438547264712217403850709528990724811757394645637385435380582111277857677409240292449664497081684442240279329970620802834216640781536640135435219978334053990

private def wt (a u : ℕ) := (weights >>> (12*(a*32+u%32))) % 4096

private def step (a r d : ℕ) : ℕ :=
  if r%2 = d%2 then (if a=d then 1 else 1000) * wt a ((r+64-d)/2*13) else 0

private def test (a r : ℕ) :=
  1500 ≤ wt a r ∧ wt a r ≤ 2200 ∧
    step a r 0 + step a r 1 + step a r 2 + step a r 3 + step a r 4 +
    step a r 5 + step a r 6 + step a r 7 + step a r 8 + step a r 9 ≤ 4504 * wt a r

set_option maxRecDepth 5000 in
private lemma table_check {a : ℕ} (ha : a ≤ 9) (u : ℕ) :
    1500 ≤ wt a u ∧ wt a u ≤ 2200 ∧
      ∑ d ∈ range 10, step a (u%64) d ≤ 4504 * wt a u := by
  have test_all : ∀ i : Fin 10, ∀ j : Fin 64, test i.val j.val := by
    unfold test
    decide +kernel
  have h : test a (u%64) := test_all ⟨a,by omega⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
  have he : wt a (u%64) = wt a u := by unfold wt;rw [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 64)]
  unfold test at h
  rw [he] at h
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  exact h

private def freq (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1, x => freq a t (x/10) + if a=x%10 then 1 else 0

private lemma next_state (a x r d : ℕ) (h : x%64 = r) (hd : x%10 = d) :
    step a r d = (if a=d then 1 else 1000) * wt a (x/10) := by
  unfold step
  rw [if_pos (by omega : r%2 = d%2)]
  unfold wt
  rw [show ((r+64-d)/2*13)%32 = x/10%32 by omega]

private lemma fiber_step {a u t m d : ℕ} (ht : 5 ≤ t) (A : Finset ℕ)
    (hs : ∀ x ∈ A, x < 10^(t+1) ∧ x ≡ u [MOD 2^(t+1)] ∧ freq a (t+1) x ≤ m ∧ x%10=d)
    (ih : ∀ u m (T : Finset ℕ), (∀ x ∈ T, x < 10^t ∧ x ≡ u [MOD 2^t] ∧ freq a t x ≤ m) →
      T.card * 1000^t ≤ wt a u * 4504^t * 1000^m) :
    A.card * 1000^(t+1) ≤ step a (u%64) d * 4504^t * 1000^m := by
  rcases A.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  obtain ⟨_,hu,hcnt,hd⟩ := hs x hx
  have h64 : x%64 = u%64 := hu.of_dvd (pow_dvd_pow 2 (by omega : 6 ≤ t+1))
  rw [next_state a _ _ _ h64 hd]
  let T := A.image (·/10)
  have he : T.card = A.card := card_image_of_injOn (by
    intro p hp q hq h
    have he := (hs p hp).2.2.2
    have hf := (hs q hq).2.2.2
    change p/10 = q/10 at h
    omega)
  have hh (y : ℕ) (hy : y ∈ T) : y < 10^t ∧ y ≡ x/10 [MOD 2^t] ∧
      freq a t y + (if a=d then 1 else 0) ≤ m := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hz1,hz2,hz3,hz4⟩ := hs z hz
    rw [freq,hz4] at hz3
    rw [pow_succ] at hz1
    refine ⟨by omega,?_,hz3⟩
    have hc := hz2.trans hu.symm
    rw [←Nat.mod_add_div z 10,←Nat.mod_add_div x 10,hz4,hd,pow_succ'] at hc
    have hh := Nat.ModEq.add_left_cancel (Nat.ModEq.refl d) hc
    rw [show 10=2*5 by rfl, mul_assoc,mul_assoc] at hh
    exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 5).pow_left t).gcd_eq_one
      (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hh)
  rw [freq,hd] at hcnt
  split_ifs at * with h
  · obtain ⟨l,rfl⟩ : ∃ l, m=l+1 := ⟨m-1,by omega⟩
    have hu := ih (x/10) l T (fun y hy => by have := hh y hy;exact ⟨this.1,this.2.1,by omega⟩)
    rw [he] at hu
    rw [one_mul,pow_succ,pow_succ 1000 l,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ hu
  · have hu := ih (x/10) m T (fun y hy => by have := hh y hy;exact ⟨this.1,this.2.1,by omega⟩)
    rw [he] at hu
    rw [pow_succ,←mul_assoc,mul_assoc 1000,mul_assoc 1000,mul_comm 1000]
    exact Nat.mul_le_mul_right _ hu

private lemma digit_bound {a : ℕ} (ha : a ≤ 9) (t u m : ℕ) (A : Finset ℕ)
    (hs : ∀ x ∈ A, x < 10^t ∧ x ≡ u [MOD 2^t] ∧ freq a t x ≤ m) :
    A.card * 1000^t ≤ wt a u * 4504^t * 1000^m := by
  induction t generalizing u m A with
  | zero =>
    have h : A.card ≤ (range 1).card := card_le_card (fun x hx => mem_range.mpr (hs x hx).1)
    rw [card_range] at h
    rw [pow_zero,pow_zero,mul_one,mul_one]
    exact (h.trans (by have := (table_check ha u).1;omega : 1 ≤ wt a u)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  | succ t ih =>
    by_cases ht : t < 5
    · have h : A.card ≤ (range (10^(t+1))).card := card_le_card (fun x hx => mem_range.mpr (hs x hx).1)
      rw [card_range] at h
      refine (Nat.mul_le_mul_right _ h).trans ?_
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity : 0 < 1000^m))
      refine le_trans ?_ (Nat.mul_le_mul_right _ (table_check ha u).1)
      interval_cases t <;> decide
    let F := fun d => A.filter fun x => x%10=d
    have hsum : ∑ d ∈ range 10, (F d).card = A.card := by
      unfold F
      rw [sum_card_fiberwise_eq_card_filter A _ (fun x => x%10)]
      simp [Nat.mod_lt _ (by decide : 0 < 10)]
    rw [←hsum,sum_mul]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (le_of_eq (by ring :
      4504 * wt a u * 4504^t = wt a u * 4504^(t+1))))
    refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (table_check ha u).2.2))
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun d _ => fiber_step (by omega) (F d) ?_ ih
    intro x hx
    obtain ⟨hy,hd⟩ := mem_filter.mp hx
    exact ⟨(hs x hy).1,(hs x hy).2.1,(hs x hy).2.2,hd⟩

private lemma number_bound {a : ℕ} (ha : a ≤ 9) (t u m : ℕ) (A : Finset ℕ)
    (hs : ∀ x ∈ A, x < 10^t ∧ x ≡ u [MOD 2^t] ∧ freq a t x ≤ m) :
    A.card * 1000^t ≤ 2200 * 1000^m * 4504^t := by
  rw [mul_right_comm 2200]
  exact (digit_bound ha t u m A hs).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (table_check ha u).2.1))

private lemma freq_split (a l r n : ℕ) :
    freq a (l+r) n = freq a l n + freq a r (n/10^l) := by
  induction l generalizing n with
  | zero => simp [freq]
  | succ l ih =>
    rw [Nat.succ_add]
    simp only [freq,ih,pow_succ' 10 l,←Nat.div_div_eq_div_mul]
    omega

private lemma freq_mod (a l n : ℕ) : freq a l (n % 10^l) = freq a l n := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    simp only [freq,pow_succ' 10 l,Nat.mod_mul_right_div_self,ih,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 (10^l))]

private lemma freq_bound {a n t : ℕ} (h : 10^t ≤ n) :
    freq a t n ≤ (Nat.digits 10 n).count a := by
  induction t generalizing n with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity) h).ne'
    rw [pow_succ] at h
    rw [freq,Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn,List.count_cons]
    simp only [beq_iff_eq,show n%10=a ↔ a=n%10 from eq_comm]
    exact Nat.add_le_add_right (ih ((Nat.le_div_iff_mul_le (by decide)).mpr h)) _

-- Adapted from my two-window sieve for A373116.

noncomputable section
variable {M : ℕ} [NeZero M]

private abbrev ch (z : ZMod M) : ℂ := ZMod.stdAddChar z

private lemma orth (x y : ZMod M) :
    ∑ t : ZMod M, ch (t*(x-y)) = if x = y then (M:ℂ) else 0 := by
  by_cases h : x = y
  · simp [h,ch,AddChar.map_zero_eq_one,ZMod.card]
  rw [if_neg h]
  simp_rw [mul_comm _ (x-y)]
  exact AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar M) (sub_ne_zero.mpr h))

private def waves {α : Type} (s : Finset α) (f : α → ZMod M) (t : ZMod M) :=
  ∑ x ∈ s, ch (t*f x)

private lemma energy {α : Type} [DecidableEq α] (s : Finset α) (f : α → ZMod M)
    (hi : Set.InjOn f (s : Set α)) :
    ∑ t : ZMod M, ‖waves s f t‖^2 = (s.card : ℝ)*M := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have h (t : ZMod M) : ((‖waves s f t‖^2 : ℝ) : ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, ch (t * (f x - f y)) := by
    rw [Complex.sq_norm,←Complex.mul_conj,waves,map_sum,sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [mul_sub,sub_eq_add_neg, ch,ch,ch,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  simp_rw [h]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl (g:=fun _ => (M : ℂ)) ?_) (by simp)
  intro x hx
  rw [sum_comm]
  simp_rw [orth]
  rw [sum_eq_single_of_mem x hx]
  · simp
  · intro y hy hne
    exact if_neg (fun he => hne (hi hy hx he.symm))

private lemma mass_bound (s : Finset (ZMod M)) (D : ℕ) (h : s.card ≤ D^2) :
    ∑ t : ZMod M, ‖waves s id t‖ ≤ (M:ℝ)*D := by
  have hb := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod M)) (fun _ => (1:ℝ))
    (fun t => ‖waves s id t‖)
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    energy s id (Set.injOn_id _)] at hb
  have ha : (s.card : ℝ) ≤ (D:ℝ)^2 := by exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  exact hb.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha
    (Nat.cast_nonneg M)) (Nat.cast_nonneg M)).trans (by ring_nf; exact le_rfl))

private def line (J : ℕ) (d s : ZMod M) := waves (range J) (fun j => j • d) s

private lemma cancel_cycles (J : ℕ) (d s : ZMod M) (h : d*s ≠ 0) :
    line J d s = line (J % addOrderOf d) d s := by
  have hn : ch (d*s) ≠ 1 := by
    intro he
    apply (ZMod.isPrimitive_stdAddChar M) h
    ext t
    rw [AddChar.mulShift_apply,← ZMod.natCast_zmod_val t,← nsmul_eq_mul',
      AddChar.map_nsmul_eq_pow,show ZMod.stdAddChar (d*s) = 1 from he,one_pow]
    rfl
  have he (k : ℕ) : line k d s = (ch (d*s)^k-1)/(ch (d*s)-1) := by
    rw [← geom_sum_eq hn,line,waves]
    refine sum_congr rfl fun j _ => ?_
    rw [show s*(j • d) = j • (d*s) by simp only [nsmul_eq_mul];ring]
    exact AddChar.map_nsmul_eq_pow _ _ _
  rw [he,he,ch,←AddChar.map_nsmul_eq_pow,←AddChar.map_nsmul_eq_pow,
    ← smul_mul_assoc,← smul_mul_assoc,
    show (J % addOrderOf d) • d = J • d from nsmul_eq_nsmul_iff_modEq.mpr (Nat.mod_modEq _ _)]

private def errorMass (Y : Finset (ZMod M)) (J : ℕ) (s : ZMod M) : ℝ :=
  ∑ d : ZMod M, ‖waves Y id d‖ * ‖line (2*J % addOrderOf d) d s‖^2

private lemma err_nonneg (Y : Finset (ZMod M)) (J : ℕ) (s : ZMod M) :
    0 ≤ errorMass Y J s := sum_nonneg (fun _ _ => by positivity)

private lemma sum_errors (Y : Finset (ZMod M)) (D J : ℕ) (h : Y.card ≤ D^2) :
    ∑ s : ZMod M, errorMass Y J s ≤ (M:ℝ)*D*(2*J*M) := by
  unfold errorMass
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mass_bound Y D h)
    (by positivity : (0 : ℝ) ≤ 2*J*M))
  rw [sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi : Set.InjOn (fun j : ℕ => j • d) ↑(range (2*J % addOrderOf d)) :=
    nsmul_injOn_Iio_addOrderOf.mono (fun _ h => lt_trans (mem_range.mp h)
      (Nat.mod_lt _ (addOrderOf_pos _)))
  unfold line
  rw [energy _ _ hi,card_range]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.mod_le (2*J) (addOrderOf d)

private def hits (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :=
  (range J).filter fun j => x + j • s ∈ Y

private def grid (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :=
  (range (2*J) ×ˢ range (2*J)).filter fun p => x + p.1 • s - p.2 • s ∈ Y

omit [NeZero M] in
private lemma repeat_hits (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :
    J * (hits Y J x s).card ≤ (grid Y J x s).card := by
  rw [show J * (hits Y J x s).card = ((range J) ×ˢ hits Y J x s).card by
    rw [card_product,card_range]]
  refine card_le_card_of_injOn (fun p => (p.1+p.2,p.1)) ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hj,hy⟩ := mem_filter.mp hj
    simp only [mem_range] at hi hj
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩,?_⟩
    dsimp only
    rwa [add_smul,add_comm (i • s),← add_assoc,add_sub_cancel_right]
  · rintro ⟨a,b⟩ _ ⟨c,e⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega

private lemma grid_spectrum (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :
    (grid Y J x s).card * (M:ℂ) = ∑ d : ZMod M,
      (waves Y id d * (starRingEnd ℂ) (ch (d*x))) *
      ((starRingEnd ℂ) (line (2*J) d s) * line (2*J) d s) := by
  unfold grid
  rw [card_filter,Nat.cast_sum,sum_mul,sum_product]
  have eq (i j : ℕ) : ((↑(if x + i • s - j • s ∈ Y then 1 else 0 : ℕ)) : ℂ)*M =
      ∑ d : ZMod M, ∑ y ∈ Y, ch (d * (y - (x + i • s - j • s))) := by
    rw [sum_comm]
    simp_rw [orth]
    simp [apply_ite (Nat.cast : ℕ → ℂ),ite_mul]
  simp_rw [eq]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  unfold line waves
  rw [map_sum,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  change ch _ = ch (d*y) * (starRingEnd ℂ) (ch (d*x)) *
    ((starRingEnd ℂ) (ch (s*(i • d))) * ch (s*(j • d)))
  rw [show d*(y-(x+i • s-j • s)) = d*y + -(d*x) + (-(s*(i • d)) + s*(j • d)) by
    simp only [nsmul_eq_mul]; ring]
  simp only [ch,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

private lemma small_kernel (c : ℕ) :
    #{x : ZMod M | x * (c : ZMod M) = 0} ≤ M.gcd c := by
  let q := M / M.gcd c
  have hm : 0 < M := NeZero.pos _
  have he : q * M.gcd c = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hp : 0 < q := Nat.pos_of_ne_zero (fun hh => by rw [hh,zero_mul] at he; omega)
  have step (x : ZMod M) (hx : x * (c : ZMod M) = 0) : q * (x.val / q) = x.val := by
    have h : c*x.val ≡ c*0 [MOD M] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val,mul_comm,hx,mul_zero]
    exact Nat.mul_div_cancel' (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_div_gcd hm h))
  rw [←card_range (M.gcd c)]
  refine card_le_card_of_injOn (fun x => x.val / q) ?_ ?_
  · intro x hx
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [mul_comm,he]
    exact x.val_lt
  · intro x hx y hy h
    apply ZMod.val_injective
    exact (step x (mem_filter.mp hx).2).symm.trans
      ((congrArg (q * ·) h).trans (step y (mem_filter.mp hy).2))

private lemma small_fiber (c : ℕ) (z : ZMod M) :
    #{x : ZMod M | x * (c : ZMod M) = z} ≤ M.gcd c := by
  by_cases hn : ∃ x : ZMod M, x * (c : ZMod M) = z
  · obtain ⟨x,rfl⟩ := hn
    refine le_trans (card_le_card_of_injOn (fun y => y-x) ?_ ?_) (small_kernel c)
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _,by rw [sub_mul,(mem_filter.mp hy).2,sub_self]⟩
    · exact fun _ _ _ _ h => sub_left_inj.mp h
  · push Not at hn
    simp [hn]

private lemma waves_le {α : Type} (s : Finset α) (f : α → ZMod M) (t : ZMod M) :
    ‖waves s f t‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [ch,AddChar.norm_apply]

private lemma one_row (Y : Finset (ZMod M)) (J : ℕ) (x : ZMod M) (s : ℕ)
    (hs : M.gcd s ≤ 4) :
    (J:ℝ) * (hits Y J x s).card * M ≤ 16*Y.card*J^2 + errorMass Y J s := by
  have h0 := congrArg norm (grid_spectrum Y J x (s:ZMod M))
  rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast] at h0
  have h1 : (J:ℝ) * (hits Y J x s).card ≤ (grid Y J x s).card := by
    exact_mod_cast repeat_hits Y J x s
  refine (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg M)).trans ?_
  rw [h0]
  refine (norm_sum_le _ _).trans ?_
  have hb : (∑ d : ZMod M, if d*(s:ZMod M) = 0 then (Y.card:ℝ) * (2*J)^2 else 0) ≤
      16*(Y.card:ℝ)*J^2 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have hc : (↑(#{d : ZMod M | d*(s:ZMod M)=0}) : ℝ) ≤ 4 := by
      exact_mod_cast (small_kernel (M:=M) s).trans hs
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (Y.card:ℝ)*(2*J)^2)).trans
      (le_of_eq (by ring))
  refine le_trans ?_ (add_le_add_left hb (errorMass Y J s))
  unfold errorMass
  rw [← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  simp only [norm_mul,Complex.norm_conj,ch,AddChar.norm_apply,mul_one,←sq]
  by_cases he : d*(s:ZMod M) = 0
  · rw [if_pos he]
    have hv : ‖line (2*J) d s‖ ≤ (2:ℝ)*J := by
      simpa [line] using waves_le (range (2*J)) (fun j => j • d) (s:ZMod M)
    exact le_add_of_le_of_nonneg (mul_le_mul (waves_le _ _ _) (pow_le_pow_left₀
      (norm_nonneg _) hv 2) (sq_nonneg _) (by positivity)) (by positivity)
  · rw [if_neg he,zero_add,cancel_cycles _ _ _ he]

private lemma many_rows (Y : Finset (ZMod M)) (J D B : ℕ) (hJ : 0 < J) (hd : Y.card ≤ D^2)
    (A : Finset ℕ) (x : ℕ → ZMod M) (s : ℕ → ℕ) (hs : ∀ i ∈ A, M.gcd (s i) ≤ 4)
    (hb : ∀ z : ZMod M, (A.filter fun i => (s i : ZMod M)=z).card ≤ B) :
    M * (∑ i ∈ A, (hits Y J (x i) (s i)).card) ≤ 16 * Y.card * J * A.card + 2*B*M^2*D := by
  let f := fun i => (s i:ZMod M)
  have hc : ∑ i ∈ A, errorMass Y J (f i) ≤ (B:ℝ) * (M*D*(2*J*M)) := by
    rw [←sum_fiberwise A f]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_errors Y D J hd) (Nat.cast_nonneg B))
    rw [mul_sum]
    refine sum_le_sum fun z _ => ?_
    calc
      _ = ∑ _i ∈ A.filter (fun i => f i = z), errorMass Y J z :=
        sum_congr rfl (fun _ hi => by rw [(mem_filter.mp hi).2])
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb z)) (err_nonneg _ _ _)
  have hsum := sum_le_sum (s:=A) (fun i hi => one_row Y J (x i) (s i) (hs i hi))
  rw [←sum_mul,←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  suffices (M:ℝ) * (∑ i ∈ A, ((hits Y J (x i) (s i)).card : ℝ)) ≤
      16*Y.card*J*A.card + 2*B*(M:ℝ)^2*D by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < J by exact_mod_cast hJ)
  unfold f at hc
  linarith only [hsum,hc]

end

private lemma shift_unit (v : ℕ) : ∃ c : ℕ, 2^(4*5^v) = 1+5^(v+1)*c ∧ Nat.Coprime 5 c := by
  have h : 2^(4*5^v) ≡ 1 [MOD 5^(v+1)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [←two_generator,pow_orderOf_eq_one]
  have hp : 1 ≤ 2^(4*5^v) := Nat.one_le_two_pow
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' hp).mp h.symm
  have he : 2^(4*5^v) = 1+5^(v+1)*c := by omega
  refine ⟨c,he,(Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr ?_⟩
  rintro ⟨c',rfl⟩
  have hh : 2^(4*5^v) ≡ 1 [MOD 5^(v+1+1)] := by
    rw [he,pow_succ 5 (v+1),←mul_assoc,add_comm 1 (5^(v+1)*5*c')]
    exact Nat.ModEq.modulus_mul_add
  have ht : (2 : ZMod (5^(v+1+1)))^(4*5^v) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh
  have hz := orderOf_dvd_of_pow_eq_one ht
  rw [two_generator,pow_succ] at hz
  exact (Nat.le_of_dvd (by positivity) hz).not_gt (by have := Nat.one_le_pow v 5 (by decide); omega)

private lemma distinct (v s i j : ℕ) (hi : i < 4*5^v) (hj : j < 4*5^v)
    (he : 2^(s+i) ≡ 2^(s+j) [MOD 5^(v+1)]) : i=j := by
  wlog h : i ≤ j generalizing i j
  · exact (this j i hj hi he.symm (by omega)).symm
  have hd : 2^(j-i) ≡ 1 [MOD 5^(v+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow (v+1) (s+i)).gcd_eq_one
    rw [mul_one,←pow_add,show s+i+(j-i)=s+j by omega]
    exact he.symm
  have ht : (2 : ZMod (5^(v+1)))^(j-i) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  have hz := orderOf_dvd_of_pow_eq_one ht
  rw [two_generator] at hz
  by_contra hne
  have := Nat.le_of_dvd (by omega : 0 < j-i) hz
  omega

private def low (l e : ℕ) := 2^e % 5^l
private def high (l e : ℕ) := 2^e / 5^l

private lemma words (l e : ℕ) :
    2^(l+e)%10^l = 2^l * low l e ∧ 2^(l+e)/10^l = high l e := by
  rw [pow_add,show (10:ℕ) = 2*5 by decide,mul_pow,Nat.mul_mod_mul_left,
    Nat.mul_div_mul_left _ _ (by positivity)]
  exact ⟨rfl,rfl⟩

private lemma affine {l r p c : ℕ} (h : 2^p = 1+5^l*c) (hr : r ≤ l) (e j : ℕ) :
    low l (e+p*j) = low l e ∧ high l (e+p*j) ≡ high l e + j*(2^e*c) [MOD 5^r] := by
  have shift (a : ℕ) : 2^(a+p) = 2^a + 5^l*(2^a*c) := by rw [pow_add,h]; ring
  induction j with
  | zero => simp [Nat.ModEq.refl]
  | succ j ih =>
    rw [mul_add,mul_one,←add_assoc]
    constructor
    · unfold low
      rw [shift,Nat.add_mul_mod_self_left]
      exact ih.1
    · have hc : 2^(e+p*j) ≡ 2^e [MOD 5^r] := Nat.ModEq.of_dvd (pow_dvd_pow _ hr) ih.1
      unfold high
      rw [shift,Nat.add_mul_div_left _ _ (by positivity),add_mul,one_mul,←add_assoc]
      exact ih.2.add (hc.mul_right _)

private lemma fixed_class {l e f r : ℕ} (he : r ≤ e) (hf : r ≤ f)
    (h : high l e ≡ high l f [MOD 2^r]) : low l e ≡ low l f [MOD 2^r] := by
  apply Nat.ModEq.add_right_cancel (h.mul_left (5^l))
  unfold low high
  rw [Nat.mod_add_div,Nat.mod_add_div]
  exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 he)).trans
    (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hf)).symm

private def group (A : Finset ℕ) (s l r d : ℕ) :=
  A.filter fun i => high l (s+i)%2^r=d

private lemma same_mod {s l r c i j : ℕ} (hc : Nat.Coprime 5 c)
    (hr : r ≤ l) (hs : r ≤ s) (h : high l (s+i)%2^r = high l (s+j)%2^r)
    (hz : ((2^(s+i)*c:ℕ) : ZMod (5^r)) = ((2^(s+j)*c:ℕ) : ZMod (5^r))) :
    low l (s+i) ≡ low l (s+j) [MOD 10^r] := by
  have h5 : 2^(s+i) ≡ 2^(s+j) [MOD 5^r] :=
    Nat.ModEq.cancel_right_of_coprime (hc.pow_left r).gcd_eq_one
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hz)
  rw [show (10:ℕ) = 2*5 by decide,mul_pow,←Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 2 5).pow r r)]
  refine ⟨fixed_class (by omega) (by omega) h,?_⟩
  unfold low Nat.ModEq
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 hr),Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 hr)]
  exact h5

private lemma slope_card {s v r c d : ℕ} (hc : Nat.Coprime 5 c)
    (hr : r ≤ v+1) (hs : r ≤ s) {A : Finset ℕ} (ha : A ⊆ range (4*5^v))
    (z : ZMod (5^r)) :
    ((group A s (v+1) r d).filter fun i => ((2^(s+i)*c : ℕ) : ZMod (5^r))=z).card ≤
      5^(v+1)/10^r+1 := by
  rw [←card_range (5^(v+1)/10^r+1)]
  refine card_le_card_of_injOn (fun i => low (v+1) (s+i)/10^r) ?_ ?_
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.mod_lt (2^(s+i)) (by positivity : 0 < 5^(v+1))).le))
  · intro i hi j hj he
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hi,hi''⟩ := mem_filter.mp hi
    obtain ⟨hj,hj''⟩ := mem_filter.mp hj
    have hm := same_mod hc hr hs (hi''.trans hj''.symm) (hi'.trans hj'.symm)
    apply distinct v s i j (mem_range.mp (ha hi)) (mem_range.mp (ha hj))
    change low (v+1) (s+i) = low (v+1) (s+j)
    change low (v+1) (s+i)/10^r = low (v+1) (s+j)/10^r at he
    unfold Nat.ModEq at hm
    rw [←Nat.mod_add_div (low (v+1) (s+i)) (10^r),he,hm,Nat.mod_add_div]

private lemma total_slope (k : ℕ) :
    2^(4*k) * (5^(6*k+1)/10^(4*k)+1) ≤ 6 * 25^k := by
  have hu : 2^(4*k) * (5^(6*k+1)/10^(4*k)) ≤ 25^k * 5 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 5^(4*k))
    rw [←mul_assoc,←mul_pow,show (5:ℕ)*2=10 by decide]
    refine (Nat.mul_div_le _ _).trans (le_of_eq ?_)
    rw [show (25:ℕ)=5^2 by decide,←pow_mul,←mul_assoc,←pow_add,←pow_succ]
    congr 1; omega
  have hv : (2:ℕ)^(4*k) ≤ 25^k := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  rw [mul_add,mul_one]
  omega
private lemma groups (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [add_mul,one_mul,sum_range_add,ih,sum_range_succ]

private lemma rows (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i+a*j) := by
  rw [mul_comm a b,groups,sum_comm]
  simp only [mul_comm a,add_comm]


private def T (m : ℕ) := 2200 * 1000^m

private lemma low_rate {k m z : ℕ}
    (h : z*1000^(6*k+1) ≤ T m * 4504^(6*k+1)) : z ≤ 5*T m*8360^k := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 1000^(6*k+1))
  refine h.trans ?_
  have h1 : (4504^6:ℕ)^k ≤ (8360*1000^6)^k := Nat.pow_le_pow_left (by decide) _
  rw [mul_pow] at h1
  rw [pow_succ,pow_succ,pow_mul,pow_mul]
  calc
    _ ≤ T m * (8360^k * (1000^6)^k) * 4504 := by rw [←mul_assoc];gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (T m*8360^k*(1000^6)^k)]

private lemma high_rate {k m z : ℕ}
    (h : z*1000^(4*k) ≤ T m * 4504^(4*k)) : z ≤ T m*412^k ∧ z ≤ (T m*21^k)^2 := by
  have h1 : (4504^4:ℕ)^k ≤ (412*1000^4)^k := Nat.pow_le_pow_left (by decide) _
  have hz : z ≤ T m * 412^k := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 1000^(4*k))
    refine h.trans ?_
    rw [pow_mul,pow_mul,mul_assoc]
    rw [mul_pow] at h1
    exact Nat.mul_le_mul_left _ h1
  refine ⟨hz,hz.trans ?_⟩
  rw [mul_pow,←pow_mul,mul_comm k,pow_mul]
  exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _) (Nat.pow_le_pow_left (by decide) _)

private lemma bound_rows (k m z : ℕ)
    (h : 5^(4*k)*z ≤
      16*(T m*412^k)*64^k*(5*T m*8360^k) +
      2*(6*25^k)*(5^(4*k))^2*(T m*21^k)) : z ≤ 92*(T m)^2 * 353000^k := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 5^(4*k))
  refine h.trans ?_
  have h1 : (412*64*8360:ℕ)^k ≤ (5^4*353000)^k := Nat.pow_le_pow_left (by decide) _
  have h2 : (25*5^4*21:ℕ)^k ≤ (353000:ℕ)^k := Nat.pow_le_pow_left (by decide) _
  have ha := Nat.mul_le_mul_left (80*(T m)^2) h1
  have hb := Nat.mul_le_mul_left (12*(5^4)^k)
    (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) (T m)) h2)
  simp only [pow_mul,mul_pow] at ha hb ⊢
  linarith only [ha,hb]

private def first (a m s v : ℕ) :=
  (range (4*5^v)).filter fun i => freq a (v+1) (2^(v+1)*low (v+1) (s+i)) ≤ m

private lemma first_card {a : ℕ} (ha : a ≤ 9) (m s k : ℕ) :
    (first a m s (6*k)).card ≤ 5*T m*8360^k := by
  let l := 6*k+1
  let A := first a m s (6*k)
  let X := fun i => 2^l * low l (s+i)
  have hi : Set.InjOn X A := by
    intro i h j g e
    apply distinct (6*k) s i j (mem_range.mp (mem_filter.mp h).1) (mem_range.mp (mem_filter.mp g).1)
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^l) e
  rw [←card_image_of_injOn hi]
  apply low_rate (m:=m)
  apply number_bound ha l 0
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨?_,Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _),(mem_filter.mp hi).2⟩
  unfold X
  rw [←(words l (s+i)).1]
  exact Nat.mod_lt _ (by positivity)

private def shade (a m r d : ℕ) : Finset (ZMod (5^r)) :=
  ((range (10^r)).filter fun x => x ≡ d [MOD 2^r] ∧ freq a r x ≤ m).image Nat.cast

private lemma shade_bound {a : ℕ} (ha : a ≤ 9) (m k d : ℕ) :
    (shade a m (4*k) d).card ≤ T m*412^k ∧ (shade a m (4*k) d).card ≤ (T m*21^k)^2 := by
  apply high_rate
  unfold shade
  refine (Nat.mul_le_mul_right _ card_image_le).trans (number_bound ha _ d _ _ ?_)
  intro x hx
  exact ⟨mem_range.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

private lemma sum_lines {a : ℕ} (ha : a ≤ 9) (m s k c : ℕ) (hs : 4*k ≤ s) (hc : Nat.Coprime 5 c) :
    let l := 6*k+1
    let r := 4*k
    let A := first a m s (6*k)
    ∑ d ∈ range (2^r), ∑ i ∈ group A s l r d,
      (hits (shade a m r d) (64^k) (high l (s+i)) (2^(s+i)*c : ℕ)).card ≤ 92*(T m)^2*353000^k := by
  intro l r A
  let M := 5^r
  let B := 5^l/10^r+1
  let Y := shade a m r
  let R := group A s l r
  let x := fun i => (high l (s+i) : ZMod M)
  let f := fun i => 2^(s+i)*c
  let Z := fun d => ∑ i ∈ R d, (hits (Y d) (64^k) (x i) (f i)).card
  have hu (d : ℕ) : M * Z d ≤ 16*(T m*412^k)*64^k*(R d).card + 2*B*M^2*(T m*21^k) := by
    have hy := shade_bound ha m k d
    have hh := many_rows (Y d) (64^k) (T m*21^k) B (by positivity) hy.2 (R d) x f
    refine (hh (fun i _ => ?_) (slope_card hc (by omega) hs (filter_subset _ _) (d:=d))).trans ?_
    · have ht : Nat.Coprime M (f i) := (((by decide : Nat.Coprime 5 2).pow_right (s+i)).mul_right hc).pow_left r
      exact ht.gcd_eq_one.le.trans (by decide)
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hy.1))) _
  have hA : ∑ d ∈ range (2^r), (R d).card = A.card := by
    unfold R group
    rw [sum_card_fiberwise_eq_card_filter A _ (fun i => high l (s+i)%2^r)]
    simp [Nat.mod_lt _ (by positivity : 0 < 2^r)]
  apply bound_rows k m
  change M * ∑ d ∈ range (2^r), Z d ≤ _
  rw [mul_sum]
  refine (sum_le_sum (fun d _ => hu d)).trans ?_
  rw [sum_add_distrib,←mul_sum,hA,sum_const,card_range,smul_eq_mul,
    show 2^r*(2*B*M^2*(T m*21^k)) = 2*(2^r*B)*M^2*(T m*21^k) by ring]
  have hv : 2^r*B ≤ 6*25^k := total_slope k
  have hw : A.card ≤ 5*T m*8360^k := first_card ha m s k
  change _ ≤ 16*(T m*412^k)*64^k*(5*T m*8360^k)+2*(6*25^k)*M^2*(T m*21^k)
  gcongr

private lemma visit {e p c r l a m : ℕ} (hp : 2^p = 1+5^l*c)
    (hr : r ≤ l) (he : r ≤ e) {j : ℕ} (hf : freq a (l+r) (2^(l+(e+p*j))) ≤ m) :
    freq a l (2^l * low l e) ≤ m ∧
    (high l e : ZMod (5^r)) + j • ((2^e*c : ℕ) : ZMod (5^r)) ∈ shade a m r (high l e%2^r) := by
  obtain ⟨h₁,h₂⟩ := affine hp hr e j
  rw [freq_split,←freq_mod a l (2^(l+(e+p*j))),(words l (e+p*j)).1,
    (words l (e+p*j)).2,h₁] at hf
  refine ⟨by omega,?_⟩
  let b := high l (e+p*j)
  have h2 : b ≡ high l e [MOD 2^r] := by
    have hw (i : ℕ) (hi : r ≤ i) : low l i + 5^l*high l i ≡ 0 [MOD 2^r] := by
      unfold low high
      rw [Nat.mod_add_div]
      exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hi)
    have hu := (hw (e+p*j) (by omega)).trans (hw e he).symm
    rw [h₁] at hu
    exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 5).pow r l).gcd_eq_one
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hu)
  apply mem_image.mpr
  refine ⟨b%10^r,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_,?_⟩,?_⟩
  · unfold Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) r),Nat.mod_mod]
    exact h2
  · rw [freq_mod]
    exact (Nat.le_add_left _ _).trans hf
  · have hd : b%10^r ≡ b [MOD 5^r] := Nat.mod_mod_of_dvd _
      (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) r)
    simpa only [Nat.cast_add,Nat.cast_mul,nsmul_eq_mul] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hd.trans h₂)

private def screened (a m u k : ℕ) :=
  (range (4*1000000^k)).filter fun j => freq a (10*k+1) (2^(u+j)) ≤ m

private lemma screen_bound {a : ℕ} (ha : a ≤ 9) (m u k : ℕ) (hu : 10*k+1 ≤ u) :
    (screened a m u k).card ≤ 92*(T m)^2 * 353000^k := by
  let v := 6*k
  let l := v+1
  let r := 4*k
  let s := u-l
  let p := 4*5^v
  have hl : l+r = 10*k+1 := by unfold l r v;omega
  have hs : r ≤ s := by unfold s;omega
  have hs' : l+s=u := Nat.add_sub_of_le (by omega)
  have hr : r ≤ l := by unfold l r v;omega
  have he : 4*1000000^k = p*64^k := by
    unfold p v
    rw [mul_assoc,pow_mul,←mul_pow]
    rfl
  obtain ⟨c,hp,hc⟩ := shift_unit v
  let A := first a m s v
  let g := fun i => high l (s+i)%2^r
  let z := fun i => (hits (shade a m r (g i)) (64^k) (high l (s+i)) (2^(s+i)*c : ℕ)).card
  have hz : ∑ i ∈ A, z i ≤ 92*(T m)^2 * 353000^k := by
    rw [←sum_fiberwise_of_maps_to (g:=g) (t:=range (2^r))
      (fun i _ => mem_range.mpr (Nat.mod_lt _ (by positivity))) z]
    refine le_trans (le_of_eq (sum_congr rfl fun d _ => sum_congr rfl fun i hi => ?_)) (sum_lines ha m s k c hs hc)
    exact congrArg (fun h => (hits (shade a m r h) (64^k) (high l (s+i)) (2^(s+i)*c : ℕ)).card)
      (mem_filter.mp hi).2
  refine le_trans ?_ hz
  unfold screened A first
  rw [card_filter,he,rows,sum_filter]
  refine sum_le_sum fun i _ => ?_
  have help (j : ℕ) (hj : freq a (10*k+1) (2^(u+(i+p*j))) ≤ m) :=
    visit (l:=l) (p:=p) (e:=s+i) (a:=a) (m:=m) (j:=j) hp hr (by omega)
      (by rw [hl,show l+(s+i+p*j) = u+(i+p*j) by omega]; exact hj)
  split_ifs with ht
  · unfold z hits
    rw [card_filter]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h₁ h₂ <;> try omega
    exact (h₂ (help j h₁).2).elim
  · apply le_of_eq
    apply sum_eq_zero
    intro j _
    exact if_neg (fun h => ht (help j h).1)

private lemma wide {n w : ℕ} (h : 4*w ≤ n) : 10^w ≤ 2^n := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

/-- Uniform in the starting exponent and the digit. For any fixed m the exponent
in the length is log₁₀(353000)/6 < 0.925. The initial offset handles short words. -/
theorem few_digits {a : ℕ} (ha : a ≤ 9) (m u k : ℕ) :
    ((range (4*1000000^k)).filter fun j => (Nat.digits 10 (2^(u+j))).count a ≤ m).card ≤
      40*k+4 + 92*(2200*1000^m)^2*353000^k := by
  let b := 40*k+4
  let S := screened a m (u+b) k
  have hs : S.card ≤ 92*(T m)^2*353000^k := screen_bound ha m (u+b) k (by unfold b;omega)
  refine le_trans (card_le_card (t:=range b ∪ S.image (b+·)) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add (le_of_eq (card_range _)) (card_image_le.trans hs)))
  intro i hi
  obtain ⟨hr,h⟩ := mem_filter.mp hi
  have hi := mem_range.mp hr
  apply mem_union.mpr
  rcases lt_or_ge i b with h₁|h₁
  · exact Or.inl (mem_range.mpr h₁)
  refine Or.inr (mem_image.mpr ⟨i-b,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩)
  rw [show u+b+(i-b)=u+i by omega]
  exact (freq_bound (wide (by unfold b at h₁;omega))).trans h

private lemma cost (k : ℕ) :
    2^(k/100) * (92*(T (k/100))^2*353000^k) ≤ 92*2200^2*420000^k := by
  have h : (2000000:ℕ)^(k/100)*353000^k ≤ 420000^k := by
    apply (Nat.pow_le_pow_iff_left (by decide : (100:ℕ) ≠ 0)).mp
    rw [mul_pow,←pow_mul,←pow_mul 353000,mul_comm k,pow_mul 353000,
      ←pow_mul 420000,mul_comm k,pow_mul 420000]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2000000)
      (show k/100*100 ≤ k by omega))) ?_
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  unfold T
  rw [mul_pow,←pow_mul 1000,mul_comm (k/100),pow_mul 1000]
  have hz := Nat.mul_le_mul_left (92*2200^2) h
  rw [show (2000000:ℕ) = 2*1000^2 by decide,mul_pow] at hz
  linarith only [hz]

/-- The exceptional set still has a power saving when the multiplicity grows
linearly in k, i.e. logarithmically in the length of the interval. -/
theorem few_logarithmic {a : ℕ} (ha : a ≤ 9) (u k : ℕ) :
    ((range (4*1000000^k)).filter fun j => (Nat.digits 10 (2^(u+j))).count a ≤ k/100).card ≤
      40*k+4 + 92*2200^2*420000^k := by
  refine (few_digits ha (k/100) u k).trans (Nat.add_le_add_left ?_ _)
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(k/100))).trans (cost k)

private lemma places (a b t n : ℕ) :
    ((range b).filter fun i => n/10^(t+i)%10 = a).card = freq a b (n/10^t) := by
  induction b generalizing t with
  | zero => simp [freq]
  | succ b ih =>
    rw [freq,show n/10^t/10=n/10^(t+1) by
      rw [Nat.div_div_eq_div_mul,pow_succ],←ih,card_filter,card_filter]
    conv_lhs => rw [Nat.add_comm b 1,sum_range_add,sum_range_one,add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) ?_
    · intro i _
      rw [add_assoc t 1 i]
    · change (if n/10^t%10=a then 1 else 0) = (if a=n/10^t%10 then 1 else 0)
      split_ifs <;> omega

private lemma enough {k : ℕ} (hk : 1 ≤ k) : 4*(10*k+1+200*k+200*k) ≤ 4*1000000^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ,←mul_assoc]; omega

private lemma dominate {k : ℕ} (hk : 150 ≤ k) :
    6*(92*2200^2*420000^k) < ((720:ℕ)^k)^2 := by
  rw [←pow_mul,mul_comm k,pow_mul]
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih => rw [pow_succ 420000,pow_succ (720^2),←mul_assoc,←mul_assoc]; omega

/-- Under the two moment estimates every digit eventually occurs more than
⌊log₁₀₀₀₀₀₀(n/4)/100⌋ times, simultaneously. -/
theorem logarithmic (h₁ : H1) (h₂ : H2) : ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, a ≤ 9 →
    Nat.log 1000000 (n/4) / 100 < (Nat.digits 10 (2^n)).count a := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (Eventually.and h₁ h₂)
  apply eventually_atTop.mpr
  refine ⟨4*1000000^(K+150),?_⟩
  intro n hn a ha
  let k := Nat.log 1000000 (n/4)
  have hk : K+150 ≤ k := Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr
    (by rw [mul_comm];exact hn))
  let L := 4*1000000^k
  let q := n/L
  let i := n%L
  have hL : 0 < L := by unfold L; positivity
  have hl : L ≤ n := by
    unfold L
    rw [mul_comm,←Nat.le_div_iff_mul_le (by decide)]
    exact Nat.pow_log_le_self _ (by have : 4 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hn;omega)
  have hq : 1 ≤ q := Nat.div_pos hl hL
  have hq' : q < 1000000 := by
    have h : n/4 < 1000000^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.div_lt_iff_lt_mul (by decide),pow_succ] at h
    exact (Nat.div_lt_iff_lt_mul hL).mpr (by unfold L;convert h using 1; ring)
  let d := 10*k+1
  let w := 200*k
  let X := fun j => 2^(q*L+j)
  let C := fun t b j => ((range b).filter fun t' => X j/10^(t+t')%10 = a).card
  let S := (range L).filter fun j => C 0 d j ≤ k/100
  let W := fun t j => (720:ℝ)^k / 2^(C t w j)
  obtain ⟨h₃,h₄⟩ := hK k (by omega)
  have hm : ∑ j ∈ S, (W d j + W (d+w) j) ≤ 2*(S.card:ℝ) := h₃ a q ha hq hq'
  have hc : ∑ j ∈ S, (W d j - 1) * (W (d+w) j - 1) ≤ 4*(S.card:ℝ) := h₄ a q ha hq hq'
  have prod : ∑ j ∈ S, W d j * W (d+w) j ≤ 6*(S.card:ℝ) := by
    have hh := add_le_add hm hc
    rw [←sum_add_distrib] at hh
    refine (sum_le_sum ?_).trans (hh.trans (by linarith))
    intro j _
    linarith
  have hsize : 4*(d+w+w) ≤ L := enough (k:=k) (by omega)
  have hS : S.card ≤ 92*(T (k/100))^2*353000^k := by
    have h : S = screened a (k/100) (q*L) k := by
      unfold S C screened
      simp only [places,pow_zero,Nat.div_one]
      rfl
    rw [h]
    exact screen_bound ha _ _ _ (by
      have hb := Nat.le_mul_of_pos_left L hq
      unfold d at hsize;omega)
  by_contra! hf
  have he : q*L+i=n := by unfold i q;rw [mul_comm,Nat.div_add_mod]
  have hrow : C 0 d i + C d w i + C (d+w) w i ≤ k/100 := by
    have ht := (freq_bound (a:=a) (wide (hsize.trans hl))).trans hf
    rw [freq_split a (d+w),freq_split a d] at ht
    unfold C X
    simp only [places,he,pow_zero,Nat.div_one]
    exact ht
  have hi : i ∈ S := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hL),by omega⟩
  have hh := (single_le_sum (f:=fun j => W d j * W (d+w) j)
    (fun _ _ => by unfold W; positivity) hi).trans prod
  unfold W at hh
  rw [div_mul_div_comm,←sq,←pow_add,div_le_iff₀ (by positivity)] at hh
  have hnat : ((720:ℕ)^k)^2 ≤ 6*S.card*2^(C d w i+C (d+w) w i) := by exact_mod_cast hh
  apply (dominate (k:=k) (by omega)).not_ge
  refine hnat.trans ?_
  rw [mul_assoc,mul_comm S.card]
  exact Nat.mul_le_mul_left 6 ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega :
    C d w i+C (d+w) w i ≤ k/100)) hS).trans (cost k))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330024.main := by
  intro h₁ h₂ a m ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (logarithmic h₁ h₂)
  apply (Set.finite_Iio (N+4*1000000^(100*m))).subset
  intro n hn
  change (Nat.digits 10 (2^n)).count a = m at hn
  change n < _
  by_contra! h
  have hk := hN n (by omega) a ha
  have hmin : 100*m ≤ Nat.log 1000000 (n/4) := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm];omega))
  omega

end OMA.R_oeis_a330024_R1
