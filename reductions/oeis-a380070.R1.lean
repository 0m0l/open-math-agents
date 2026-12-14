import OMAStatements.S_oeis_a380070
import Mathlib

-- Reduction oeis-a380070.R1
-- Credit: @para1lel
/-!
Square pyramidal numbers with a nonzero digit product divisible by the index.

The earlier A380070 notes of @MBimrose and @wzwzwz9394 discuss smoothness
and single-block counting. Here `census` certifies exactly 105 indices below
10^90 by walking geometric progressions and testing triples of decimal digits.

The unconditional `thin` bound uses the lowest 20k+6 digits for indices below
2^(4·10^(6k)). It saves a power over the cubic bound in the logarithm of the
cutoff. On the 2-axis we use two words, the second affine in the row variable.
Both the normalized cubic and its logarithmic derivative give bounded fibers.
On the 5-axis we count words in fixed classes modulo powers of 5. The transfer
and Fourier arguments adapt my A330024 (#293478) and A373116 (#293322) work.

H1 and H2 are open bounds on the marginal and centered mixed moments for two
further digit blocks. Their combination bounds the total product weight by six
times the size of the screened set, too little for even one zero-free survivor
in a sufficiently large shell. Only the finiteness conclusion needs H1 and H2.
-/
namespace OMA.R_oeis_a380070_R1
open Finset OMA.S_oeis_a380070

open Filter

/-- Marginal exponential moments for two adjacent interior blocks, on indices
surviving a multiplicative restriction and a much shorter suffix test. -/
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let L : ℕ → ℕ := fun j => 2^(4*1000000^j)
    let d := 20*(k+1)+6
    let w := 600*(k+1)
    let S := (Ico (L k) (L (k+1))).filter fun n =>
      n.primeFactors ⊆ ({2,3,5,7} : Finset ℕ) ∧ ¬20 ∣ n ∧
      ((range d).filter fun i => sp n/10^i%10=0).card=0
    let W := fun t n => (2:ℝ)^(30*(k+1)) /
      2^((range w).filter fun i => sp n/10^(t+i)%10=0).card
    ∑ n ∈ S, (W d n + W (d+w) n) ≤ 2*(S.card:ℝ)

/-- A one-sided correlation bound on the two centered weights. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let L : ℕ → ℕ := fun j => 2^(4*1000000^j)
    let d := 20*(k+1)+6
    let w := 600*(k+1)
    let S := (Ico (L k) (L (k+1))).filter fun n =>
      n.primeFactors ⊆ ({2,3,5,7} : Finset ℕ) ∧ ¬20 ∣ n ∧
      ((range d).filter fun i => sp n/10^i%10=0).card=0
    let W := fun t n => (2:ℝ)^(30*(k+1)) /
      2^((range w).filter fun i => sp n/10^(t+i)%10=0).card
    ∑ n ∈ S, (W d n-1)*(W (d+w) n-1) ≤ 4*(S.card:ℝ)

private def valid (n : ℕ) :=
  0 < n ∧ 0 ∉ Nat.digits 10 (sp n) ∧ n ∣ (Nat.digits 10 (sp n)).prod

lemma six (n : ℕ) : 6 * sp n = n*(n+1)*(2*n+1) := by
  unfold sp
  apply Nat.mul_div_cancel'
  have h : ∀ i : Fin 6, 6 ∣ i.val*(i.val+1)*(2*i.val+1) := by decide
  have h₁ : n ≡ n%6 [MOD 6] := (Nat.mod_mod _ _).symm
  exact (((h₁.mul (h₁.add_right 1)).mul ((h₁.mul_left 2).add_right 1)).dvd_iff
    (dvd_refl 6)).mpr (h ⟨_,Nat.mod_lt _ (by decide)⟩)

private lemma sp_pos {n : ℕ} (h : 0 < n) : 0 < sp n := by
  have hs := six n
  have : 0 < n*(n+1)*(2*n+1) := by positivity
  omega

private lemma no_twenty {n : ℕ} (h : valid n) : ¬ 20 ∣ n := by
  have hn := (sp_pos h.1).ne'
  have hz := h.2.1
  rw [Nat.digits_eq_cons_digits_div (by decide) hn,List.mem_cons] at hz
  intro hd
  have ht : 20 ∣ 6*sp n := by rw [six];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  omega

private lemma factor_digit {p : ℕ} (hp : p.Prime) {l : List ℕ} (h : p ∣ l.prod) :
    ∃ x ∈ l, p ∣ x := by
  induction l with
  | nil => exact (hp.not_dvd_one h).elim
  | cons d l ih =>
    rw [List.prod_cons,hp.dvd_mul] at h
    rcases h with hd|hl
    · exact ⟨d,List.mem_cons_self,hd⟩
    obtain ⟨x,hx,hd⟩ := ih hl
    exact ⟨x,List.mem_cons_of_mem _ hx,hd⟩

private lemma support {n : ℕ} (h : valid n) : n.primeFactors ⊆ ({2,3,5,7} : Finset ℕ) := by
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨x,hx,he⟩ := factor_digit hp (hd.trans h.2.2)
  have hx' := Nat.digits_lt_base (by decide) hx
  have hm := Nat.le_of_dvd (Nat.pos_of_ne_zero (fun H => h.2.1 (H ▸ hx))) he
  have hr : ∀ i : Fin 10, i.val.Prime → i.val ∈ ({2,3,5,7} : Finset ℕ) := by decide
  exact hr ⟨p,by omega⟩ hp

private lemma smooth {n : ℕ} (h : 0 < n) (hs : n.primeFactors ⊆ ({2,3,5,7} : Finset ℕ))
    (h20 : ¬20 ∣ n) : ∃ a b c d : ℕ, n = 2^a*3^b*5^c*7^d ∧ (a ≤ 1 ∨ c=0) := by
  let S : Finset ℕ := {2,3,5,7}
  change n.primeFactors ⊆ S at hs
  have he : n = ∏ p ∈ S, p^n.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization h.ne').trans (prod_subset hs ?_)
    intro p hp hne
    have hr : ∀ i ∈ S, Nat.Prime i := by unfold S;decide
    rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hne (Nat.mem_primeFactors.mpr
      ⟨hr p hp,hd,h.ne'⟩)),pow_zero]
  simp [S,←mul_assoc] at he
  refine ⟨_,_,_,_,he,?_⟩
  by_contra! ha
  apply h20
  rw [he]
  exact ((by decide : Nat.Coprime 4 5).mul_dvd_of_dvd_of_dvd
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (by omega : 2 ≤ n.factorization 2)) _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 5 ha.2) _) _))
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

private def lineHits (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :=
  (range J).filter fun j => x + j • s ∈ Y

private def grid (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :=
  (range (2*J) ×ˢ range (2*J)).filter fun p => x + p.1 • s - p.2 • s ∈ Y

omit [NeZero M] in
private lemma repeat_hits (Y : Finset (ZMod M)) (J : ℕ) (x s : ZMod M) :
    J * (lineHits Y J x s).card ≤ (grid Y J x s).card := by
  rw [show J * (lineHits Y J x s).card = ((range J) ×ˢ lineHits Y J x s).card by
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
    (J:ℝ) * (lineHits Y J x s).card * M ≤ 16*Y.card*J^2 + errorMass Y J s := by
  have h0 := congrArg norm (grid_spectrum Y J x (s:ZMod M))
  rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast] at h0
  have h1 : (J:ℝ) * (lineHits Y J x s).card ≤ (grid Y J x s).card := by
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
    M * (∑ i ∈ A, (lineHits Y J (x i) (s i)).card) ≤ 16 * Y.card * J * A.card + 2*B*M^2*D := by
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
  suffices (M:ℝ) * (∑ i ∈ A, ((lineHits Y J (x i) (s i)).card : ℝ)) ≤
      16*Y.card*J*A.card + 2*B*(M:ℝ)^2*D by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < J by exact_mod_cast hJ)
  unfold f at hc
  linarith only [hsum,hc]

end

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


private def volume (k : ℕ) := 4*1000000^k
private def width (k : ℕ) := 20*k+6

private lemma separate_fives {k s i j : ℕ} (hi : i < volume k) (hj : j < volume k)
    (h : 5^(s+i) ≡ 5^(s+j) [MOD 2^(20*k+5)]) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  by_contra hne
  let n := j-i
  have hn : 0 < n := by unfold n; omega
  let t := 20*k+5
  have hh : 1 ≡ 5^n [MOD 2^t] := by
    apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 5).pow t (s+i)).gcd_eq_one
    rw [mul_one,←pow_add,show s+i+n=s+j by unfold n;omega]
    exact h
  have he : 1 ≡ 5^(2*n) [MOD 2^t] := by rw [two_mul n,pow_add 5 n n];simpa using hh.mul hh
  have hs : 1 < 5^(2*n) := Nat.one_lt_pow (by omega) (by decide)
  have hd := (padicValNat_dvd_iff_le (by omega : 5^(2*n)-1 ≠ 0)).mp
    ((Nat.modEq_iff_dvd' hs.le).mp he)
  have hp := padicValNat.pow_two_sub_one (by decide : 1 < 5) (by decide)
    (by omega : 2*n ≠ 0) (even_two_mul n)
  rw [show padicValNat 2 (5+1)=1 by decide +kernel,
    show padicValNat 2 (5-1)=2 by decide +kernel] at hp
  have hm : 2^(20*k+3) ∣ 2*n := (padicValNat_dvd_iff_le (by omega)).mpr (by unfold t at hd; omega)
  have hh := Nat.le_of_dvd (by omega : 0 < 2*n) hm
  have hb : 2*volume k ≤ 2^(20*k+3) := by
    unfold volume
    rw [pow_add,pow_mul,mul_comm _ (2^3),←mul_assoc]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by decide) _)
  unfold n at hh
  omega

private lemma pyramid_cancel {t x y : ℕ} (hp : x ≡ y [MOD 2])
    (he : sp x ≡ sp y [MOD 2^t]) : x ≡ y [MOD 2^t] := by
  let C := 2*(x^2+x*y+y^2)+3*(x+y)+1
  have hc : Nat.Coprime 2 C := by
    apply Nat.coprime_two_left.mpr
    unfold Nat.ModEq at hp
    unfold C Odd
    exact ⟨x^2+x*y+y^2+3*((x+y)/2),by omega⟩
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left t).gcd_eq_one
  have h := he.mul_left 6
  rw [six,six] at h
  have h' := h.add_right (x*y*(2*x+2*y+3))
  convert h' using 1 <;> unfold C <;> ring

private lemma distinct_sp {k s i j a u : ℕ} (ha : a ≤ 1) (hu : Nat.Coprime 2 u)
    (hi : i < volume k) (hj : j < volume k)
    (h : sp (2^a*u*5^(s+i)) ≡ sp (2^a*u*5^(s+j)) [MOD 10^(width k)]) : i = j := by
  have he := pyramid_cancel (t:=width k) (x:=2^a*u*5^(s+i)) (y:=2^a*u*5^(s+j))
    (by
      have ht (n : ℕ) : 5^n ≡ 1 [MOD 2] := by simpa using (show 5 ≡ 1 [MOD 2] by decide).pow n
      exact ((ht _).trans (ht _).symm).mul_left _)
    (h.of_dvd (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _))
  have ht := he.mul_left (2^(1-a))
  simp only [←mul_assoc,←pow_add,Nat.sub_add_cancel ha,pow_one] at ht
  simp only [mul_assoc] at ht
  have hm : 2^width k = 2 * 2^(20*k+5) := pow_succ' 2 _
  rw [hm] at ht
  exact separate_fives hi hj (Nat.ModEq.cancel_left_of_coprime (hu.pow_left _).gcd_eq_one
    (Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) ht))

-- V(x) = x(1+Dx)(1+2Dx), W(x) = x V'(x). Both derivatives are
-- units at 5, so in each residue class both maps preserve separation.
private def cube (a b x : ℕ) := x + a*x^2 + b*x^3
private def V (D : ℕ) := cube (3*D) (2*D^2)
private def W (D : ℕ) := cube (6*D) (6*D^2)
private def slopeFactor (a b x y : ℕ) := 1+a*(x+y)+b*(x^2+x*y+y^2)

private lemma recover {x y a b r : ℕ} (h : x ≡ y [MOD 5])
    (hu : Nat.Coprime 5 (1+2*a*x+3*b*x^2))
    (he : cube a b x ≡ cube a b y [MOD 5^r]) : x ≡ y [MOD 5^r] := by
  have hc : Nat.Coprime 5 (slopeFactor a b x y) := by
    have hh : slopeFactor a b x x ≡ slopeFactor a b x y [MOD 5] :=
      (((h.add_left x).mul_left a).add_left 1).add
        ((((h.mul_left x).add_left (x^2)).add (h.pow 2)).mul_left b)
    rw [show slopeFactor a b x x = 1+2*a*x+3*b*x^2 by unfold slopeFactor;ring] at hh
    rw [Nat.prime_five.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero,←show
      (1+2*a*x+3*b*x^2)%5=slopeFactor a b x y%5 from hh,←Nat.dvd_iff_mod_eq_zero]
    exact Nat.prime_five.coprime_iff_not_dvd.mp hu
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_left r).gcd_eq_one
  convert he.add_right (a*x*y+b*x*y*(x+y)) using 1 <;> unfold slopeFactor cube <;> ring

private lemma good5 (x : ℕ) : Nat.Coprime 5 (1+6*x+6*x^2) ∧ Nat.Coprime 5 (1+12*x+18*x^2) := by
  have h : ∀ i : Fin 5, Nat.Coprime 5 (1+6*i.val+6*i.val^2) ∧
      Nat.Coprime 5 (1+12*i.val+18*i.val^2) := by decide
  have hh (a b : ℕ) : Nat.Coprime 5 (1+a*x+b*x^2) ↔ Nat.Coprime 5 (1+a*(x%5)+b*(x%5)^2) := by
    simp only [Nat.prime_five.coprime_iff_not_dvd,Nat.dvd_iff_mod_eq_zero]
    have he := (Nat.mod_modEq x 5).symm
    rw [show (1+a*x+b*x^2)%5=(1+a*(x%5)+b*(x%5)^2)%5 from
      ((he.mul_left a).add_left 1).add ((he.pow 2).mul_left b)]
  rw [hh 6 6,hh 12 18]
  exact h ⟨_,Nat.mod_lt _ (by decide)⟩

private lemma V_inj {D x y r : ℕ} (h : x ≡ y [MOD 5]) (he : V D x ≡ V D y [MOD 5^r]) :
    x ≡ y [MOD 5^r] := by
  refine recover h ?_ he
  convert (good5 (D*x)).1 using 1
  ring

private lemma W_inj {D x y r : ℕ} (h : x ≡ y [MOD 5]) (he : W D x ≡ W D y [MOD 5^r]) :
    x ≡ y [MOD 5^r] := by
  refine recover h ?_ he
  convert (good5 (D*x)).2 using 1
  ring

private lemma W_unit {x : ℕ} (hx : Nat.Coprime 5 x) (D : ℕ) : Nat.Coprime 5 (W D x) := by
  convert hx.mul_right (good5 (D*x)).1 using 1
  unfold W cube
  ring

private lemma cube_mod {m x y : ℕ} (h : x ≡ y [MOD m]) (a b : ℕ) :
    cube a b x ≡ cube a b y [MOD m] :=
  (h.add ((h.pow 2).mul_left a)).add ((h.pow 3).mul_left b)

private lemma Veq (l x : ℕ) : sp (6*2^l*x) = 2^l * V (6*2^l) x := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [six]
  unfold V cube
  ring

private lemma expand (D x z : ℕ) : V D (x*(1+z)) =
    V D x + z * W D x + z^2*(3*D*x^2+2*D^2*x^3*(3+z)) := by
  unfold V W cube
  ring

private def point (u e : ℕ) := u * 2^e
private def valAt (l u e : ℕ) := V (6*2^l) (point u e)
private def vel (l u e : ℕ) := W (6*2^l) (point u e)
private def low (l u e : ℕ) := valAt l u e % 5^l
private def high (l u e : ℕ) := valAt l u e / 5^l

private lemma words (l u e : ℕ) :
    sp (6*2^l*point u e)%10^l = 2^l*low l u e ∧
    sp (6*2^l*point u e)/10^l = high l u e := by
  rw [Veq,show (10:ℕ) = 2*5 by decide,mul_pow,Nat.mul_mod_mul_left,
    Nat.mul_div_mul_left _ _ (by positivity)]
  exact ⟨rfl,rfl⟩

private lemma affine {l r p c : ℕ} (h : 2^p = 1+5^l*c) (hr : r ≤ l) (u e j : ℕ) :
    point u (e+p*j) ≡ point u e [MOD 5^l] ∧ low l u (e+p*j) = low l u e ∧
    high l u (e+p*j) ≡ high l u e + j*(vel l u e*c) [MOD 5^r] := by
  let D := 6*2^l
  have shift (i : ℕ) : point u (i+p) = point u i * (1+5^l*c) := by
    unfold point;rw [pow_add,h,mul_assoc]
  have hstep (i : ℕ) : ∃ z, valAt l u (i+p) = valAt l u i + 5^l*(vel l u i*c + 5^l*z) := by
    let x := point u i
    refine ⟨c^2*(3*D*x^2+2*D^2*x^3*(3+5^l*c)),?_⟩
    unfold valAt vel
    rw [shift,expand]
    unfold D x
    ring
  induction j with
  | zero => simp [Nat.ModEq.refl]
  | succ j ih =>
    rw [mul_add,mul_one,←add_assoc]
    have hp : point u (e+p*j+p) ≡ point u e [MOD 5^l] := by
      rw [shift,mul_add,mul_one,add_comm,←mul_assoc,mul_comm (point u (e+p*j)) (5^l),mul_assoc]
      exact Nat.ModEq.modulus_mul_add.trans ih.1
    refine ⟨hp,cube_mod hp _ _,?_⟩
    obtain ⟨z,hz⟩ := hstep (e+p*j)
    unfold high
    rw [hz,Nat.add_mul_div_left _ _ (by positivity),add_mul,one_mul,
      ←add_assoc _ (j*(vel l u e*c))]
    apply ih.2.2.add
    rw [add_comm]
    refine Nat.ModEq.trans (Nat.ModEq.of_dvd (pow_dvd_pow 5 hr) Nat.ModEq.modulus_mul_add) ?_
    exact (cube_mod (ih.1.of_dvd (pow_dvd_pow 5 hr)) _ _).mul_right _

private lemma val_zero {l u e r : ℕ} (he : r ≤ e) :
    low l u e + 5^l*high l u e ≡ 0 [MOD 2^r] := by
  unfold low high
  rw [Nat.mod_add_div]
  have hp : point u e ≡ 0 [MOD 2^r] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (pow_dvd_pow _ he) _)
  simpa [valAt,V,cube] using cube_mod hp (3*(6*2^l)) (2*(6*2^l)^2)

private lemma same_mod {s l r c i j u : ℕ} (hc : Nat.Coprime 5 c)
    (hr : r ≤ l) (hs : r ≤ s) (he : point u (s+i) ≡ point u (s+j) [MOD 5])
    (h : high l u (s+i)%2^r = high l u (s+j)%2^r)
    (hz : ((vel l u (s+i)*c:ℕ) : ZMod (5^r)) = ((vel l u (s+j)*c:ℕ) : ZMod (5^r))) :
    low l u (s+i) ≡ low l u (s+j) [MOD 10^r] := by
  have h5 : point u (s+i) ≡ point u (s+j) [MOD 5^r] := W_inj (D:=6*2^l) he
    (Nat.ModEq.cancel_right_of_coprime (hc.pow_left r).gcd_eq_one
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp hz))
  rw [show (10:ℕ) = 2*5 by decide,mul_pow,←Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 2 5).pow r r)]
  constructor
  · have hh : high l u (s+i) ≡ high l u (s+j) [MOD 2^r] := h
    apply Nat.ModEq.add_right_cancel (hh.mul_left (5^l))
    exact (val_zero (by omega)).trans (val_zero (by omega)).symm
  · unfold low Nat.ModEq
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 hr),Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 hr)]
    exact cube_mod h5 _ _
private lemma groups (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [add_mul,one_mul,sum_range_add,ih,sum_range_succ]

private lemma rows (a b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i+a*j) := by
  rw [mul_comm a b,groups,sum_comm]
  simp only [mul_comm a,add_comm]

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
private def shade (a m r d : ℕ) : Finset (ZMod (5^r)) :=
  ((range (10^r)).filter fun x => x ≡ d [MOD 2^r] ∧ freq a r x ≤ m).image Nat.cast

private lemma shade_bound {a : ℕ} (ha : a ≤ 9) (m k d : ℕ) :
    (shade a m (4*k) d).card ≤ T m*412^k ∧ (shade a m (4*k) d).card ≤ (T m*21^k)^2 := by
  apply high_rate
  unfold shade
  refine (Nat.mul_le_mul_right _ card_image_le).trans (number_bound ha _ d _ _ ?_)
  intro x hx
  exact ⟨mem_range.mp (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩


private def first (u tag s v : ℕ) :=
  (range (4*5^v)).filter fun i => point u (s+i)%5=tag ∧ freq 0 (v+1) (2^(v+1)*low (v+1) u (s+i)) ≤ 0

private lemma low_inj {u tag s v : ℕ} (hu : Nat.Coprime 5 u) :
    Set.InjOn (fun i => low (v+1) u (s+i)) ↑(first u tag s v) := by
  intro i hi j hj he
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  apply distinct v s i j (mem_range.mp hi) (mem_range.mp hj)
  exact Nat.ModEq.cancel_left_of_coprime (hu.pow_left (v+1)).gcd_eq_one
    (V_inj (D:=6*2^(v+1)) (x:=point u (s+i)) (y:=point u (s+j)) (hi'.1.trans hj'.1.symm) he)

private lemma first_card {u : ℕ} (hu : Nat.Coprime 5 u) (tag s k : ℕ) :
    (first u tag s (6*k)).card ≤ 5*T 0*8360^k := by
  let l := 6*k+1
  let A := first u tag s (6*k)
  let X := fun i => 2^l * low l u (s+i)
  have hi : Set.InjOn X A := fun _ h _ g e => low_inj hu h g
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^l) e)
  rw [←card_image_of_injOn hi]
  apply low_rate (m:=0)
  apply number_bound (by decide : 0 ≤ 9) l 0
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨?_,Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _),(mem_filter.mp hi).2.2⟩
  unfold X
  rw [←(words l u (s+i)).1]
  exact Nat.mod_lt _ (by positivity)

private def group (A : Finset ℕ) (u s l r d : ℕ) :=
  A.filter fun i => high l u (s+i)%2^r=d

private lemma slope_card {u s v r c : ℕ} (hu : Nat.Coprime 5 u) (hc : Nat.Coprime 5 c)
    (hr : r ≤ v+1) (hs : r ≤ s) (tag d : ℕ) (z : ZMod (5^r)) :
    ((group (first u tag s v) u s (v+1) r d).filter fun i =>
      ((vel (v+1) u (s+i)*c : ℕ) : ZMod (5^r))=z).card ≤ 5^(v+1)/10^r+1 := by
  rw [←card_range (5^(v+1)/10^r+1)]
  refine card_le_card_of_injOn (fun i => low (v+1) u (s+i)/10^r) ?_ ?_
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.mod_lt (valAt (v+1) u (s+i)) (by positivity : 0 < 5^(v+1))).le))
  · intro i hi j hj he
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hi,hi''⟩ := mem_filter.mp hi
    obtain ⟨hj,hj''⟩ := mem_filter.mp hj
    have hm := same_mod (s:=s) (i:=i) (j:=j) (u:=u) hc hr hs
      ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm)
      (hi''.trans hj''.symm) (hi'.trans hj'.symm)
    apply low_inj hu hi hj
    change low (v+1) u (s+i)/10^r = low (v+1) u (s+j)/10^r at he
    change low (v+1) u (s+i) = low (v+1) u (s+j)
    unfold Nat.ModEq at hm
    rw [←Nat.mod_add_div (low (v+1) u (s+i)) (10^r),he,hm,Nat.mod_add_div]

private lemma sum_lines {u : ℕ} (hu : Nat.Coprime 5 u) (tag s k c : ℕ)
    (hs : 4*k ≤ s) (hc : Nat.Coprime 5 c) :
    let l := 6*k+1
    let r := 4*k
    let A := first u tag s (6*k)
    ∑ d ∈ range (2^r), ∑ i ∈ group A u s l r d,
      (lineHits (shade 0 0 r d) (64^k) (high l u (s+i)) (vel l u (s+i)*c : ℕ)).card ≤
        92*(T 0)^2*353000^k := by
  intro l r A
  let M := 5^r
  let B := 5^l/10^r+1
  let Y := shade 0 0 r
  let R := group A u s l r
  let x := fun i => (high l u (s+i) : ZMod M)
  let f := fun i => vel l u (s+i)*c
  let Z := fun d => ∑ i ∈ R d, (lineHits (Y d) (64^k) (x i) (f i)).card
  have hz (d : ℕ) : M * Z d ≤ 16*(T 0*412^k)*64^k*(R d).card + 2*B*M^2*(T 0*21^k) := by
    have hy := shade_bound (by decide : 0 ≤ 9) 0 k d
    have hh := many_rows (Y d) (64^k) (T 0*21^k) B (by positivity) hy.2 (R d) x f
    refine (hh (fun i _ => ?_) (slope_card hu hc (by omega) hs tag d)).trans ?_
    · have ht : Nat.Coprime M (f i) := ((W_unit (hu.mul_right
        ((by decide : Nat.Coprime 5 2).pow_right (s+i))) (6*2^l)).mul_right hc).pow_left r
      exact ht.gcd_eq_one.le.trans (by decide)
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hy.1))) _
  have hA : ∑ d ∈ range (2^r), (R d).card = A.card := by
    unfold R group
    rw [sum_card_fiberwise_eq_card_filter A _ (fun i => high l u (s+i)%2^r)]
    simp [Nat.mod_lt _ (by positivity : 0 < 2^r)]
  apply bound_rows k 0
  change M * ∑ d ∈ range (2^r), Z d ≤ _
  rw [mul_sum]
  refine (sum_le_sum (fun d _ => hz d)).trans ?_
  rw [sum_add_distrib,←mul_sum,hA,sum_const,card_range,smul_eq_mul,
    show 2^r*(2*B*M^2*(T 0*21^k)) = 2*(2^r*B)*M^2*(T 0*21^k) by ring]
  have hv : 2^r*B ≤ 6*25^k := total_slope k
  have hw : A.card ≤ 5*T 0*8360^k := first_card hu tag s k
  change _ ≤ 16*(T 0*412^k)*64^k*(5*T 0*8360^k)+2*(6*25^k)*M^2*(T 0*21^k)
  gcongr

private lemma visit {u e p c r l tag : ℕ} (hp : 2^p = 1+5^l*c)
    (hr : r ≤ l) (hl : 0 < l) (he : r ≤ e) {j : ℕ}
    (hf : point u (e+p*j)%5=tag ∧ freq 0 (l+r) (sp (6*2^l*point u (e+p*j))) ≤ 0) :
    (point u e%5=tag ∧ freq 0 l (2^l * low l u e) ≤ 0) ∧
    (high l u e : ZMod (5^r)) + j • ((vel l u e*c : ℕ) : ZMod (5^r)) ∈ shade 0 0 r (high l u e%2^r) := by
  obtain ⟨h₀,h₁,h₂⟩ := affine hp hr u e j
  obtain ⟨htag,hf⟩ := hf
  rw [freq_split,←freq_mod 0 l (sp (6*2^l*point u (e+p*j))),(words l u (e+p*j)).1,
    (words l u (e+p*j)).2,h₁] at hf
  have hh : point u (e+p*j) ≡ point u e [MOD 5] := h₀.of_dvd (dvd_pow_self 5 hl.ne')
  refine ⟨⟨Eq.trans (Eq.symm hh) htag,by omega⟩,?_⟩
  let b := high l u (e+p*j)
  have h2 : b ≡ high l u e [MOD 2^r] := by
    have ha := (val_zero (l:=l) (u:=u) (e:=e+p*j) (by omega : r ≤ e+p*j)).trans
      (val_zero (l:=l) (u:=u) he).symm
    rw [h₁] at ha
    exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 5).pow r l).gcd_eq_one
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) ha)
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

private def screened (u tag s k : ℕ) :=
  (range (volume k)).filter fun j => point u (s+j)%5=tag ∧
    freq 0 (10*k+1) (sp (6*2^(6*k+1)*point u (s+j))) ≤ 0

private lemma screen_bound {u : ℕ} (hu : Nat.Coprime 5 u) (tag s k : ℕ) (hs : 4*k ≤ s) :
    (screened u tag s k).card ≤ 92*(T 0)^2 * 353000^k := by
  let v := 6*k
  let l := v+1
  let r := 4*k
  let p := 4*5^v
  have hl : l+r = 10*k+1 := by unfold l r v;omega
  have hr : r ≤ l := by unfold l r v;omega
  have he : volume k = p*64^k := by
    unfold volume p v
    rw [mul_assoc,pow_mul,←mul_pow]
    rfl
  obtain ⟨c,hp,hc⟩ := shift_unit v
  let A := first u tag s v
  let g := fun i => high l u (s+i)%2^r
  let z := fun i => (lineHits (shade 0 0 r (g i)) (64^k) (high l u (s+i)) (vel l u (s+i)*c : ℕ)).card
  have hz : ∑ i ∈ A, z i ≤ 92*(T 0)^2 * 353000^k := by
    rw [←sum_fiberwise_of_maps_to (g:=g) (t:=range (2^r))
      (fun i _ => mem_range.mpr (Nat.mod_lt _ (by positivity))) z]
    refine le_trans (le_of_eq (sum_congr rfl fun d _ => sum_congr rfl fun i hi => ?_)) (sum_lines hu tag s k c hs hc)
    exact congrArg (fun h => (lineHits (shade 0 0 r h) (64^k) (high l u (s+i)) (vel l u (s+i)*c : ℕ)).card)
      (mem_filter.mp hi).2
  refine le_trans ?_ hz
  unfold screened A first
  rw [card_filter,he,rows,sum_filter]
  refine sum_le_sum fun i _ => ?_
  have help (j : ℕ) (hj : point u (s+(i+p*j))%5=tag ∧
      freq 0 (10*k+1) (sp (6*2^l*point u (s+(i+p*j)))) ≤ 0) :=
    visit (u:=u) (l:=l) (p:=p) (e:=s+i) (tag:=tag) (j:=j) hp hr (by unfold l;omega) (by omega)
      (by rw [hl,add_assoc s i]; exact hj)
  split_ifs with ht
  · unfold z lineHits
    rw [card_filter]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h₁ h₂ <;> try omega
    exact (h₂ (help j h₁).2).elim
  · apply le_of_eq
    apply sum_eq_zero
    intro j _
    exact if_neg (fun h => ht (help j h).1)
private def w5table : ℕ := 2544248263844531472274267114284899225330453659360455733094547586668129153008906359238719283084745972275016326719604713913825146979243057973615172053619997236123885084682415509741294115142095859377597629458379273260594900094314756629471043239337967555470983913686770478274709761681094839503716949072650744492515904460093538106510185815969268759171835105414245688237791220662800872625678464014523031784777865288629417561055798171797957228478009653899839165113684135302925808390779658466692285286322145809856547681964713226732632285394024440000196616527271190347575812183968330888131171095455643270306985431502422765976577027537422315592256665

-- A state is a quotient residue modulo 125. The next decimal digit is
-- determined modulo 5. After removing it divide the difference by 10.
private def w5 (u : ℕ) := (w5table >>> (17*(u%125))) % 131072

private def branch5 (r d : ℕ) :=
  if r%5 = d%5 ∧ d ≠ 0 then w5 ((r+625-d)/5*63) else 0

set_option maxRecDepth 5000 in
private lemma eigen5 (u : ℕ) : 10000 ≤ w5 u ∧ w5 u ≤ 70000 ∧
    (∑ d ∈ range 10, branch5 (u%625) d) * 1000 ≤ 1898*w5 u := by
  have hc : ∀ i : Fin 625, 10000 ≤ w5 i.val ∧ w5 i.val ≤ 70000 ∧
      (branch5 i.val 0 + branch5 i.val 1 + branch5 i.val 2 + branch5 i.val 3 +
       branch5 i.val 4 + branch5 i.val 5 + branch5 i.val 6 + branch5 i.val 7 +
       branch5 i.val 8 + branch5 i.val 9)*1000 ≤ 1898*w5 i.val := by decide +kernel
  have h := hc ⟨u%625,Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have he : w5 (u%625) = w5 u := by unfold w5;rw [Nat.mod_mod_of_dvd _ (by decide : 125 ∣ 625)]
  rw [he] at h
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  exact h

private lemma weight5 (t u : ℕ) (A : Finset ℕ)
    (hs : ∀ x ∈ A, x < 10^t ∧ x ≡ u [MOD 5^t] ∧ freq 0 t x = 0) :
    A.card * 1000^t ≤ w5 u * 1898^t := by
  induction t generalizing u A with
  | zero =>
    have h : A.card ≤ (range 1).card := card_le_card (fun x hx => mem_range.mpr (hs x hx).1)
    have := (eigen5 u).1
    simp only [pow_zero,mul_one,card_range] at h ⊢
    omega
  | succ t ih =>
    by_cases ht : t < 3
    · have h : A.card ≤ (range (10^(t+1))).card := card_le_card (fun x hx => mem_range.mpr (hs x hx).1)
      rw [card_range] at h
      refine (Nat.mul_le_mul_right _ h).trans (le_trans ?_ (Nat.mul_le_mul_right _ (eigen5 u).1))
      interval_cases t <;> decide
    let F := fun d => A.filter fun x => x%10=d
    have hsum : ∑ d ∈ range 10, (F d).card = A.card := by
      unfold F
      rw [sum_card_fiberwise_eq_card_filter A _ (fun x => x%10)]
      simp [Nat.mod_lt _ (by decide : 0 < 10)]
    rw [←hsum,sum_mul]
    refine le_trans ?_ (le_of_eq (by ring : 1898 * w5 u * 1898^t = w5 u * 1898^(t+1)))
    refine le_trans ?_ (Nat.mul_le_mul_right _ (eigen5 u).2.2)
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun d _ => ?_
    rcases (F d).eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    obtain ⟨_,hu,hcnt⟩ := hs x hx
    have he : x%625 = u%625 := hu.of_dvd (pow_dvd_pow 5 (by omega : 4 ≤ t+1))
    rw [freq,hd] at hcnt
    have hn : d ≠ 0 := by rintro rfl; simp at hcnt
    have hb : branch5 (u%625) d = w5 (x/10) := by
      unfold branch5
      rw [if_pos (show u%625%5 = d%5 ∧ d ≠ 0 from ⟨by omega,hn⟩)]
      unfold w5
      rw [show ((u%625+625-d)/5*63)%125 = x/10%125 by omega]
    let S := (F d).image (·/10)
    have hi : S.card = (F d).card := card_image_of_injOn (by
      intro i hi j hj h
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      change i/10 = j/10 at h
      omega)
    have hf (y : ℕ) (hy : y ∈ S) : y < 10^t ∧ y ≡ x/10 [MOD 5^t] ∧ freq 0 t y = 0 := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨hz,hzd⟩ := mem_filter.mp hz
      obtain ⟨hz1,hz2,hz3⟩ := hs z hz
      rw [freq] at hz3
      rw [pow_succ] at hz1
      refine ⟨by omega,?_,by omega⟩
      have hh := hz2.trans hu.symm
      rw [←Nat.mod_add_div z 10,←Nat.mod_add_div x 10,hzd,hd,pow_succ'] at hh
      have hc := Nat.ModEq.add_left_cancel (Nat.ModEq.refl d) hh
      rw [show 10=5*2 by rfl, mul_assoc,mul_assoc] at hc
      exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow_left t).gcd_eq_one
        (Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) hc)
    have hw := ih (x/10) S hf
    rw [hi] at hw
    rw [hb,pow_succ,←mul_assoc,mul_right_comm (w5 _)]
    exact Nat.mul_le_mul_right _ hw


private lemma count5 {k s a u : ℕ} (ha : a ≤ 1) (hu : Nat.Coprime 2 u) (hs : width k ≤ s)
    (A : Finset ℕ) (h : ∀ i ∈ A, i < volume k ∧ freq 0 (width k) (sp (2^a*u*5^(s+i))) = 0) :
    A.card ≤ 4480000 * 369000^k := by
  let t := width k
  let X := fun i => sp (2^a*u*5^(s+i)) % 10^t
  have hi : Set.InjOn X A := fun i hi j hj e => distinct_sp ha hu (h i hi).1 (h j hj).1 e
  have hw : (A.image X).card * 1000^t ≤ w5 0 * 1898^t := by
    apply weight5
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    let n := 2^a*u*5^(s+i)
    have hv := (h i hi).2
    have hd : 5^t ∣ n := dvd_mul_of_dvd_right (pow_dvd_pow _ (hs.trans (Nat.le_add_right s i))) _
    refine ⟨Nat.mod_lt _ (by positivity),?_,?_⟩
    · refine (Nat.mod_mod_of_dvd (sp n) (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) t) :
         sp n % 10^t ≡ sp n [MOD 5^t]).trans (Nat.modEq_zero_iff_dvd.mpr ?_)
      apply ((by decide : Nat.Coprime 5 6).pow_left t).dvd_of_dvd_mul_left
      rw [six]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    · unfold X
      rw [freq_mod]
      exact hv
  rw [card_image_of_injOn hi] at hw
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 1000^t)
  refine hw.trans ?_
  have he : 1898^20 ≤ 369000*1000^20 := by decide +kernel
  have hr := Nat.pow_le_pow_left he k
  rw [mul_pow] at hr
  unfold t width
  rw [pow_add,pow_mul,pow_add,pow_mul]
  have hm := Nat.mul_le_mul (eigen5 0).2.1 (Nat.mul_le_mul hr (by decide : 1898^6 ≤ 64*1000^6))
  exact hm.trans (le_of_eq (by ring))

private def runs (k : ℕ) (f : ℕ → ℕ) :=
  ((range (volume k)).filter fun i => freq 0 (width k) (sp (f i))=0).image f

private lemma in_runs {k e n : ℕ} (f : ℕ → ℕ) (he : e < volume k) (hn : n = f e)
    (hz : freq 0 (width k) (sp n)=0) : n ∈ runs k f := by
  subst n
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_range.mpr he,hz⟩,rfl⟩

private lemma initial_bound (k : ℕ) : width k ≤ 26 * 369000^k := by
  have h : k < 369000^k := Nat.lt_pow_self (by decide)
  unfold width
  omega

private lemma run_bound (k : ℕ) (f : ℕ → ℕ)
    (h : ∀ A : Finset ℕ,
       (∀ i ∈ A, i < volume k ∧ freq 0 (width k) (sp (f (width k+i)))=0) →
       A.card ≤ 2300000000 * 369000^k) : (runs k f).card ≤ 2400000000 * 369000^k := by
  let A := (range (volume k)).filter fun i => freq 0 (width k) (sp (f (width k+i)))=0
  have ha := h A (fun i hi => ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
  have hs : runs k f ⊆ (range (width k)).image f ∪ A.image (fun i => f (width k+i)) := by
    intro n hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hn
    obtain ⟨he,hz⟩ := mem_filter.mp he
    apply mem_union.mpr
    by_cases hl : e < width k
    · exact .inl (mem_image.mpr ⟨e,mem_range.mpr hl,rfl⟩)
    have he' := mem_range.mp he
    right
    refine mem_image.mpr ⟨e-width k,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
    · rwa [Nat.add_sub_of_le (by omega : width k ≤ e)]
    · rw [Nat.add_sub_of_le (by omega : width k ≤ e)]
  refine (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans ?_))
  rw [card_range]
  have := initial_bound k
  omega

private lemma axis5 (k b d a : ℕ) (ha : a ≤ 1) :
    (runs k (fun c => 2^a*3^b*5^c*7^d)).card ≤ 2400000000 * 369000^k := by
  apply run_bound
  intro A h
  have hc : Nat.Coprime 2 (3^b*7^d) :=
    ((by decide : Nat.Coprime 2 3).pow_right b).mul_right ((by decide : Nat.Coprime 2 7).pow_right d)
  refine (count5 (k:=k) ha hc (le_refl _) A ?_).trans (Nat.mul_le_mul_right _ (by decide))
  intro i hi
  have hh := h i hi
  rw [show 2^a * (3^b*7^d) * 5^(width k+i) = 2^a*3^b*5^(width k+i)*7^d by ring]
  exact hh

private lemma axis2 (k b d : ℕ) :
    (runs k (fun a => 2^a*3^(b+1)*7^d)).card ≤ 2400000000 * 369000^k := by
  apply run_bound
  intro A h
  let u := 3^b*7^d
  let s := 14*k+4
  have hu : Nat.Coprime 5 u := ((by decide : Nat.Coprime 5 3).pow_right b).mul_right
    ((by decide : Nat.Coprime 5 7).pow_right d)
  have ht : A ⊆ (range 5).biUnion (fun tag => screened u tag s k) := by
    intro i hi
    obtain ⟨hi,hz⟩ := h i hi
    refine mem_biUnion.mpr ⟨point u (s+i)%5,mem_range.mpr (Nat.mod_lt _ (by decide)),
      mem_filter.mpr ⟨mem_range.mpr hi,rfl,?_⟩⟩
    have he : 6*2^(6*k+1)*point u (s+i) = 2^(width k+i)*3^(b+1)*7^d := by
      unfold point u
      rw [show width k+i = (6*k+1)+(s+i)+1 by unfold width s;omega,
        pow_succ 2 (6*k+1+(s+i)),pow_add 2 (6*k+1),pow_succ 3]
      ring
    rw [he]
    conv_lhs at hz => arg 2; rw [show width k = 10*k+1+(10*k+5) by unfold width;omega]
    rw [freq_split] at hz
    omega
  refine (card_le_card ht).trans ((card_biUnion_le_card_mul _ _ _
    (fun tag _ => screen_bound hu tag s k (by unfold s;omega))).trans ?_)
  rw [card_range,←mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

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


/-- The local test is weaker than divisibility by the product. Only the
last 20k+6 places must be zero-free. The exponent of log n is below 2.93. -/
theorem thin (k : ℕ) (S : Finset ℕ) (h : ∀ n ∈ S, 0 < n ∧ n < 2^(4*1000000^k) ∧
    n.primeFactors ⊆ ({2,3,5,7} : Finset ℕ) ∧ ¬20 ∣ n ∧
    ((range (20*k+6)).filter fun i => sp n / 10^i % 10 = 0).card = 0) :
    S.card ≤ 120000000000 * 369000000000000000^k := by
  let I := range (volume k)
  let B := I ×ˢ I
  let X := fun p : ℕ × ℕ => runs k (fun a => 2^a*3^(p.1+1)*7^p.2)
  let Y := fun (a : ℕ) (p : ℕ × ℕ) => runs k (fun c => 2^a*3^p.1*5^c*7^p.2)
  let Z := B.image fun p => 2^p.1*7^p.2
  have hs : S ⊆ (B.biUnion X ∪ B.biUnion (Y 0)) ∪ (B.biUnion (Y 1) ∪ Z) := by
    intro n hn
    obtain ⟨hn,hn',hp,h20,hz⟩ := h n hn
    obtain ⟨a,b,c,d,he,hac⟩ := smooth hn hp h20
    have sm {p j : ℕ} (h₂ : 2 ≤ p) (hd : p^j ∣ n) : j < volume k :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt ((Nat.pow_le_pow_left h₂ j).trans (Nat.le_of_dvd hn hd)) hn')
    have ha : a < volume k := sm (p:=2) (by decide) (by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have hb : b < volume k := sm (p:=3) (by decide) (by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have hc : c < volume k := sm (p:=5) (by decide) (by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have hd : d < volume k := sm (p:=7) (by decide) (by rw [he];exact dvd_mul_left _ _)
    have H : freq 0 (width k) (sp n) = 0 := by
      have hh := places 0 (width k) 0 (sp n)
      simp only [pow_zero,Nat.div_one,zero_add] at hh
      exact hh.symm.trans hz
    have hB : (b,d) ∈ B := mem_product.mpr ⟨mem_range.mpr hb,mem_range.mpr hd⟩
    simp only [mem_union]
    rcases hac with h₁|rfl
    · interval_cases a
      · exact .inl (.inr (mem_biUnion.mpr ⟨(b,d),hB,in_runs _ hc he H⟩))
      · exact .inr (.inl (mem_biUnion.mpr ⟨(b,d),hB,in_runs _ hc he H⟩))
    · simp only [pow_zero,mul_one] at he
      cases b with
      | zero =>
        simp only [pow_zero,mul_one] at he
        exact .inr (.inr (mem_image.mpr ⟨(a,d),mem_product.mpr
          ⟨mem_range.mpr ha,mem_range.mpr hd⟩,he.symm⟩))
      | succ b =>
        exact .inl (.inl (mem_biUnion.mpr ⟨(b,d),mem_product.mpr
          ⟨mem_range.mpr (by omega : b < volume k),mem_range.mpr hd⟩,in_runs _ ha he H⟩))
  let C := 2400000000 * 369000^k
  have hx : (B.biUnion X).card ≤ B.card*C := card_biUnion_le_card_mul B X C
    (fun p _ => axis2 k p.1 p.2)
  have hy (a : ℕ) (ha : a ≤ 1) : (B.biUnion (Y a)).card ≤ B.card*C :=
    card_biUnion_le_card_mul B (Y a) C (fun p _ => axis5 k p.1 p.2 a ha)
  have hz : Z.card ≤ B.card := card_image_le
  refine (card_le_card hs).trans ((card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hx (hy 0 (by decide))))
    ((card_union_le _ _).trans (Nat.add_le_add (hy 1 (by decide)) hz))).trans ?_))
  have ht : 1 ≤ 369000^k := Nat.one_le_pow _ _ (by decide)
  have hb : B.card = 16 * 1000000000000^k := by
    unfold B I volume
    rw [card_product,card_range,mul_mul_mul_comm,←mul_pow]
    rfl
  rw [hb,show (369000000000000000:ℕ) = 1000000000000 * 369000 by decide,mul_pow]
  unfold C
  nlinarith only [Nat.mul_le_mul_left (1000000000000^k) ht, Nat.zero_le (1000000000000^k)]

private lemma room {k : ℕ} (hk : 1 ≤ k) :
    4*(20*(k+1)+6+600*(k+1)+600*(k+1)) ≤ 4*1000000^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ,←mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul ih (by decide : 2 ≤ 1000000))
    clear ih
    omega

private lemma dominant {j : ℕ} (hj : 40 ≤ j) :
    6 * (120000000000 * 369000000000000000^j) < (2^(30*j))^2 := by
  have h : 6*120000000000 < 2^j := lt_of_lt_of_le (by decide : 6*120000000000 < 2^40)
    (Nat.pow_le_pow_right (by decide) hj)
  rw [←mul_assoc]
  refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity)) ?_
  rw [←mul_pow,←pow_mul,show 30*j*2=60*j by omega,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

private lemma no_member (h₁ : H1) (h₂ : H2) : ∀ᶠ n : ℕ in atTop, ¬ valid n := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (Eventually.and h₁ h₂)
  let L : ℕ → ℕ := fun j => 2^(4*1000000^j)
  apply eventually_atTop.mpr
  refine ⟨L (K+40),?_⟩
  intro n hn hv
  let e := Nat.log 2 n
  let k := Nat.log 1000000 (e/4)
  have he : 4*1000000^(K+40) ≤ e := Nat.le_log_of_pow_le (by decide) hn
  have hk : K+40 ≤ k := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm];exact he))
  have hl : L k ≤ n := by
    apply Nat.pow_le_of_le_log hv.1.ne'
    rw [mul_comm,←Nat.le_div_iff_mul_le (by decide)]
    have hl : 4 ≤ e := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) he
    exact Nat.pow_log_le_self _ (by omega)
  have hu : n < L (k+1) := by
    refine (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hv.1.ne').mp ?_
    have hb : e/4 < 1000000^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.div_lt_iff_lt_mul (by decide),mul_comm] at hb
    exact hb
  let d := 20*(k+1)+6
  let w := 600*(k+1)
  let S := (Ico (L k) (L (k+1))).filter fun x =>
    x.primeFactors ⊆ ({2,3,5,7} : Finset ℕ) ∧ ¬20 ∣ x ∧
    ((range d).filter fun i => sp x/10^i%10=0).card=0
  let C := fun t b x => ((range b).filter fun i => sp x/10^(t+i)%10=0).card
  let W := fun t x => (2:ℝ)^(30*(k+1)) / 2^(C t w x)
  have hs : S.card ≤ 120000000000 * 369000000000000000^(k+1) := by
    apply thin
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hx
    exact ⟨lt_of_lt_of_le (by unfold L;positivity) hlo,hhi,hf⟩
  have hsize : 10^(d+w+w) ≤ sp n := by
    have ht : 10^(d+w+w) ≤ n := by
      refine le_trans (Nat.pow_le_pow_left (by decide : 10 ≤ 2^4) _) ?_
      rw [←pow_mul]
      exact le_trans (Nat.pow_le_pow_right (by decide) (room (k:=k) (by omega))) hl
    apply ht.trans
    have h := six n
    have hpos := hv.1
    nlinarith [Nat.mul_le_mul_left (n^2) (show 1 ≤ n by omega), Nat.mul_le_mul_left n hpos]
  have hz : C 0 d n + C d w n + C (d+w) w n ≤ 0 := by
    have ht := (freq_bound (a:=0) hsize).trans (List.count_eq_zero_of_not_mem hv.2.1).le
    rw [freq_split 0 (d+w),freq_split 0 d] at ht
    simp only [C,places,pow_zero,Nat.div_one]
    exact ht
  have hi : n ∈ S := by
    have hzero : C 0 d n = 0 := by omega
    simp only [C,zero_add] at hzero
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,support hv,no_twenty hv,hzero⟩
  obtain ⟨h₃,h₄⟩ := hK k (by omega)
  have hm : ∑ x ∈ S, (W d x + W (d+w) x) ≤ 2*(S.card:ℝ) := h₃
  have hc : ∑ x ∈ S, (W d x - 1)*(W (d+w) x - 1) ≤ 4*(S.card:ℝ) := h₄
  have hprod : ∑ x ∈ S, W d x * W (d+w) x ≤ 6*(S.card:ℝ) := by
    have hh := add_le_add hm hc
    rw [←sum_add_distrib] at hh
    refine (sum_le_sum ?_).trans (hh.trans (by linarith))
    intro x _
    linarith
  have ht := (single_le_sum (f:=fun x => W d x * W (d+w) x)
    (fun _ _ => by unfold W;positivity) hi).trans hprod
  simp only [W,show C d w n = 0 by omega,show C (d+w) w n = 0 by omega,
    pow_zero,div_one,←sq] at ht
  have hfinal : (2^(30*(k+1)))^2 ≤ 6*S.card := by exact_mod_cast ht
  exact (dominant (j:=k+1) (by omega)).not_ge (hfinal.trans (Nat.mul_le_mul_left _ hs))

-- A table of products for all 000 through 999, padded on the left.
private def table : ℕ := 14215474538921952444608970781737013971345036389299639028230539119231774577162088177506033134600460897917856834246119905493079677169119414462057598143530374826312088488251504286846111269298613411173559178614288933994929019623200262036222104430166943411110874443229855314841250745028993955170541148849289217266278760448685860299571084103188523520410273862196921879416948486369177730048654383332822496304249648944649681834991238832401896138256782192990255832628543278762847101641557212790790293616987291979704717570727063811299406512508456585830518618855236502389664450680300556649072945914738301424499810204055330513383145363915572089261505520413971007799842530491813695480314320927923365929928812118417584368903342905111833336804858572901932903677631284904262212497577649686496475969432532660904441565007813627473854039228107199523566503170306413917273404266311904275403623975442496670516354398612935834171634179466206549815568703318709600271865554344229236391935292262479915170433844509264320108293710229505270045224513224610997816385366869286160255156060389082612871938338832305533146270814344741453395101907638692743646615802422143955663211231617963013345137001703105077236373011765826618002674308757448424670395427418755833445829852649132759712376457823958977841667558508894356452964063098642994417899116649365544852629508031516778513720502702120067718249270787216634245824859089420127862073824284638029078304569853597895762204417899291722291693967912617127188158900958244657018799954537477985500420746576650589899415629538081467257749936731278060716911487113257240142734231666002028442642573232277935603928276370764597386712492384602130665387949795411773623072766869383290231888217864443220027017469883428673696026844774009753465626427379695781661655536561581244194473842133309641903990662559947472671468109294470936214186978361270695436275857905516892686839796953636811288255099274586749929766793921287623990690018749727638647469338489564227639516485418957989383993035124047112174887375295295524934161498431884308324085395330061423776897789398349519611373156949933797234330476823882386381453237005369932014388960588355194413372942850591327321624572004801099891328080460659718663972389327652564089226562733769579158507230145525137083877820369603190840323023063464603076840645034257064886024136031324489386139283987232870498889417965447890039015852731567111850152554683364387126189057008002565190217832083199375343901237787639920099186263590706828405157115184514235634352494389380837517811348667227721073188769042602798447137213693347952958850505350495993421800582031732552937997419906428361351423814780955972573317471734293406141635618462354832475530625740506947303303984544535869229924532307250413414296722467105499956352351484064769632732764885019622199992378401308129399283664748467587351707559679058966655147825017575249740127987307540281040997033476789872978298157872573754364556083347171184153123497700424770063297403892433309882776039103739518969627986805547347813833125339108957163763837087776768000
private def hits : List ℕ := [
  1, 5, 10, 25, 28,
  30, 45, 70, 216, 270,
  350, 486, 576, 588, 768,
  1296, 2016, 2025, 2688, 3456,
  3645, 3750, 3888, 6174, 7290,
  10368, 12150, 14336, 17150, 22050,
  23328, 32256, 42525, 47250, 51030,
  55125, 60750, 72576, 112896, 118125,
  154350, 489888, 526848, 765450, 995328,
  1102248, 1548288, 1607445, 1679616, 1786050,
  4920750, 6945750, 7077888, 11943936, 12907776,
  14155776, 18670176, 18966528, 52093125, 81015228,
  125411328, 178564176, 181398528, 369056250, 468838125,
  516678750, 1004423490, 1289945088, 1365590016, 1512284256,
  1693052928, 1874923848, 2222131968, 3439853568, 5804752896,
  15315378750, 15801827328, 27088846848, 102852965376, 120846286848,
  228304355328, 252829237248, 470184984576, 956992380750, 1032386052096,
  1369826131968, 6934744793088, 10567230160896, 20479168217088, 28255869140625,
  29621654028288, 29766291010848, 37165897875456, 50848939181250, 58445914963968,
  377132488327168, 11022032328588288, 12356292221043750, 26800824268892268, 1114722084392534016,
  2037363985065443328, 3269474921688176250, 63573123477270093750, 1497120251873609851600896, 211415489396490801091938126542143488]

private def triple (x : ℕ) : ℕ := (table >>> (10*(x%1000))) % 1024

private def digitsProd : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, x =>
    bif Nat.ble x 999 then (Nat.digits 10 x).prod
    else bif Nat.beq (triple x) 0 then 0 else triple x * digitsProd k (x/1000)

set_option maxRecDepth 5000 in
private lemma triple_eq (x : ℕ) : triple x = x%10 * (x/10%10) * (x/100%10) := by
  have h : ∀ i : Fin 1000, (table >>> (10*i.val)) % 1024 =
      i.val%10 * (i.val/10%10) * (i.val/100%10) := by decide +kernel
  refine (h ⟨x%1000,Nat.mod_lt _ (by decide)⟩).trans ?_
  change x%1000%10 * (x%1000/10%10) * (x%1000/100%10) = _
  congr 1
  · congr 1 <;> omega
  · omega

private lemma digitsProd_eq {k x : ℕ} (hx : x < 1000^k) :
    digitsProd k x = (Nat.digits 10 x).prod := by
  induction k generalizing x with
  | zero => rw [pow_zero] at hx; rw [show x = 0 by omega]; rfl
  | succ k ih =>
    simp only [digitsProd, Bool.cond_eq_ite, Nat.ble_eq, Nat.beq_eq]
    split
    · rfl
    · rename_i hg
      have ht : digitsProd k (x/1000) = (Nat.digits 10 (x/1000)).prod := by
        apply ih
        rw [pow_succ'] at hx
        exact Nat.div_lt_of_lt_mul hx
      rw [ht, triple_eq, Nat.digits_eq_cons_digits_div (by decide) (by omega : x ≠ 0),
        Nat.digits_eq_cons_digits_div (by decide) (by omega : x/10 ≠ 0),
        Nat.digits_eq_cons_digits_div (by decide) (by omega : x/10/10 ≠ 0)]
      simp only [List.prod_cons,Nat.div_div_eq_div_mul,←mul_assoc]
      split
      · rename_i h
        rw [h, zero_mul]
      · rfl

private def stop := 10^90

private def keep (n : ℕ) : Bool :=
  let v := digitsProd 90 (sp n)
  v != 0 && v % n == 0

private lemma keep_iff {n : ℕ} (hn : 0 < n) (h : n < stop) : keep n ↔ valid n := by
  have hb : sp n < 1000^90 := by
    have hs := six n
    have he := Nat.mul_le_mul (Nat.mul_le_mul (le_of_lt h) (show n+1 ≤ stop by omega))
      (show 2*n+1 ≤ 2*stop by omega)
    have he' : stop * stop * (2*stop) < 6 * 1000^90 := by decide +kernel
    omega
  simp [keep,digitsProd_eq hb,valid,hn,List.prod_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]

private def checkOne (n : ℕ) := !keep n || hits.contains n

private lemma checkOne_spec {n : ℕ} (hc : checkOne n) (h : n < stop) (hv : valid n) : n ∈ hits := by
  simpa [checkOne, (keep_iff hv.1 h).mpr hv] using hc

set_option maxRecDepth 10000 in
private theorem all_hits : ∀ n ∈ hits, n < stop ∧ valid n := by
  have ha : hits.all (fun n => decide (0 < n ∧ n < stop) && keep n) := by decide +kernel
  intro n hn
  have hx := List.all_eq_true.mp ha n hn
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hx
  exact ⟨hx.1.2,(keep_iff hx.1.1 hx.1.2).mp hx.2⟩

private def walk (p : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x => bif Nat.ble stop x then true else f x && walk p f k (x*p)

private lemma walk_spec {p : ℕ} {f : ℕ → Bool} {k x j : ℕ} (hp : 0 < p)
    (h : walk p f k x) (hj : j < k) (hx : x*p^j < stop) : f (x*p^j) := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    have ht : x < stop := lt_of_le_of_lt (Nat.le_mul_of_pos_right x (pow_pos hp j)) hx
    simp only [walk,Bool.cond_eq_ite,Nat.ble_eq,if_neg ht.not_ge,Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      rw [pow_succ',←mul_assoc] at hx ⊢
      exact ih h.2 (by omega) hx

private def column := walk 7 (walk 3 checkOne 190) 107

private lemma column_spec {x b d : ℕ} (hc : column x) (hn : x*7^d*3^b < stop)
    (hv : valid (x*7^d*3^b)) : x*7^d*3^b ∈ hits := by
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro he; simpa [he] using hv.1)
  have hd : x*7^d < stop := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hn
  have hd' : d < 107 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mp
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hx) hd) (by decide +kernel)
  have hb : b < 190 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hn)
      (by decide +kernel)
  exact checkOne_spec (walk_spec (by decide : 0 < 3)
    (walk_spec (by decide : 0 < 7) hc hd' hd) hb hn) hn hv

private def RangeOK (p x lo hi : ℕ) := ∀ e, lo ≤ e → e < hi → x*p^e < stop → column (x*p^e)

private lemma portion {p x lo hi : ℕ} (hp : 0 < p)
    (h : walk p column (hi-lo) (x*p^lo)) : RangeOK p x lo hi := by
  intro e hl hh he
  rw [show e = lo + (e-lo) by omega,pow_add,←mul_assoc] at he ⊢
  exact walk_spec hp h (by omega) he

private lemma joinPortion {p x l m r : ℕ} (a : RangeOK p x l m) (b : RangeOK p x m r) :
    RangeOK p x l r := by
  intro i hi hu
  rcases lt_or_ge i m with h|h
  · exact a i hi h
  · exact b i h hu

private lemma locate {n : ℕ} (hn : n < stop) (h : valid n)
    (h₂ : RangeOK 2 1 2 300) (h₅ : RangeOK 5 1 0 129) (h₁₀ : RangeOK 5 2 0 129) :
    n ∈ hits := by
  obtain ⟨a,b,c,d,he,hac⟩ := smooth h.1 (support h) (no_twenty h)
  have hh : n = 2^a*5^c*7^d*3^b := by rw [he];ring
  rw [hh] at hn h ⊢
  apply column_spec _ hn h
  have hlo : 2^a*5^c < stop := lt_of_le_of_lt ((Nat.le_mul_of_pos_right _
      (show 0 < 7^d by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))) hn
  by_cases ha : a ≤ 1
  · have hc : c < 129 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp
      (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hlo)
        (by decide +kernel))
    interval_cases a
    · exact h₅ c (Nat.zero_le _) hc hlo
    · exact h₁₀ c (Nat.zero_le _) hc hlo
  · have hc := hac.resolve_left ha
    rw [hc,pow_zero,mul_one] at hlo ⊢
    have hu : a < 300 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_lt_of_le hlo (by decide +kernel))
    simpa only [one_mul] using h₂ a (by omega) hu (by simpa only [one_mul] using hlo)

-- Verify the geometric series of candidates in bounded pieces. The outer
-- base is 2 when 5 does not divide the index and 5 for the two other rows.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000000 in
theorem census : hits.length = 105 ∧ hits.Nodup ∧
    ∀ n : ℕ, n ∈ hits ↔ n < 10^90 ∧ valid n := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  have c0 : RangeOK 2 1 2 3 := portion (by decide) (by decide +kernel)
  have c1 : RangeOK 2 1 3 4 := portion (by decide) (by decide +kernel)
  have c2 : RangeOK 2 1 4 5 := portion (by decide) (by decide +kernel)
  have c3 : RangeOK 2 1 5 6 := portion (by decide) (by decide +kernel)
  have c4 : RangeOK 2 1 6 7 := portion (by decide) (by decide +kernel)
  have c5 : RangeOK 2 1 7 8 := portion (by decide) (by decide +kernel)
  have c6 : RangeOK 2 1 8 9 := portion (by decide) (by decide +kernel)
  have c7 : RangeOK 2 1 9 10 := portion (by decide) (by decide +kernel)
  have c8 : RangeOK 2 1 10 11 := portion (by decide) (by decide +kernel)
  have c9 : RangeOK 2 1 11 12 := portion (by decide) (by decide +kernel)
  have c10 : RangeOK 2 1 12 13 := portion (by decide) (by decide +kernel)
  have c11 : RangeOK 2 1 13 14 := portion (by decide) (by decide +kernel)
  have c12 : RangeOK 2 1 14 15 := portion (by decide) (by decide +kernel)
  have c13 : RangeOK 2 1 15 16 := portion (by decide) (by decide +kernel)
  have c14 : RangeOK 2 1 16 17 := portion (by decide) (by decide +kernel)
  have c15 : RangeOK 2 1 17 18 := portion (by decide) (by decide +kernel)
  have c16 : RangeOK 2 1 18 19 := portion (by decide) (by decide +kernel)
  have c17 : RangeOK 2 1 19 20 := portion (by decide) (by decide +kernel)
  have c18 : RangeOK 2 1 20 21 := portion (by decide) (by decide +kernel)
  have c19 : RangeOK 2 1 21 22 := portion (by decide) (by decide +kernel)
  have c20 : RangeOK 2 1 22 23 := portion (by decide) (by decide +kernel)
  have c21 : RangeOK 2 1 23 24 := portion (by decide) (by decide +kernel)
  have c22 : RangeOK 2 1 24 25 := portion (by decide) (by decide +kernel)
  have c23 : RangeOK 2 1 25 26 := portion (by decide) (by decide +kernel)
  have c24 : RangeOK 2 1 26 27 := portion (by decide) (by decide +kernel)
  have c25 : RangeOK 2 1 27 28 := portion (by decide) (by decide +kernel)
  have c26 : RangeOK 2 1 28 29 := portion (by decide) (by decide +kernel)
  have c27 : RangeOK 2 1 29 30 := portion (by decide) (by decide +kernel)
  have c28 : RangeOK 2 1 30 31 := portion (by decide) (by decide +kernel)
  have c29 : RangeOK 2 1 31 32 := portion (by decide) (by decide +kernel)
  have c30 : RangeOK 2 1 32 33 := portion (by decide) (by decide +kernel)
  have c31 : RangeOK 2 1 33 34 := portion (by decide) (by decide +kernel)
  have c32 : RangeOK 2 1 34 35 := portion (by decide) (by decide +kernel)
  have c33 : RangeOK 2 1 35 36 := portion (by decide) (by decide +kernel)
  have c34 : RangeOK 2 1 36 37 := portion (by decide) (by decide +kernel)
  have c35 : RangeOK 2 1 37 38 := portion (by decide) (by decide +kernel)
  have c36 : RangeOK 2 1 38 39 := portion (by decide) (by decide +kernel)
  have c37 : RangeOK 2 1 39 40 := portion (by decide) (by decide +kernel)
  have c38 : RangeOK 2 1 40 41 := portion (by decide) (by decide +kernel)
  have c39 : RangeOK 2 1 41 42 := portion (by decide) (by decide +kernel)
  have c40 : RangeOK 2 1 42 43 := portion (by decide) (by decide +kernel)
  have c41 : RangeOK 2 1 43 44 := portion (by decide) (by decide +kernel)
  have c42 : RangeOK 2 1 44 45 := portion (by decide) (by decide +kernel)
  have c43 : RangeOK 2 1 45 47 := portion (by decide) (by decide +kernel)
  have c44 : RangeOK 2 1 47 49 := portion (by decide) (by decide +kernel)
  have c45 : RangeOK 2 1 49 51 := portion (by decide) (by decide +kernel)
  have c46 : RangeOK 2 1 51 53 := portion (by decide) (by decide +kernel)
  have c47 : RangeOK 2 1 53 55 := portion (by decide) (by decide +kernel)
  have c48 : RangeOK 2 1 55 57 := portion (by decide) (by decide +kernel)
  have c49 : RangeOK 2 1 57 59 := portion (by decide) (by decide +kernel)
  have c50 : RangeOK 2 1 59 61 := portion (by decide) (by decide +kernel)
  have c51 : RangeOK 2 1 61 63 := portion (by decide) (by decide +kernel)
  have c52 : RangeOK 2 1 63 65 := portion (by decide) (by decide +kernel)
  have c53 : RangeOK 2 1 65 67 := portion (by decide) (by decide +kernel)
  have c54 : RangeOK 2 1 67 69 := portion (by decide) (by decide +kernel)
  have c55 : RangeOK 2 1 69 71 := portion (by decide) (by decide +kernel)
  have c56 : RangeOK 2 1 71 73 := portion (by decide) (by decide +kernel)
  have c57 : RangeOK 2 1 73 75 := portion (by decide) (by decide +kernel)
  have c58 : RangeOK 2 1 75 77 := portion (by decide) (by decide +kernel)
  have c59 : RangeOK 2 1 77 79 := portion (by decide) (by decide +kernel)
  have c60 : RangeOK 2 1 79 81 := portion (by decide) (by decide +kernel)
  have c61 : RangeOK 2 1 81 83 := portion (by decide) (by decide +kernel)
  have c62 : RangeOK 2 1 83 85 := portion (by decide) (by decide +kernel)
  have c63 : RangeOK 2 1 85 87 := portion (by decide) (by decide +kernel)
  have c64 : RangeOK 2 1 87 89 := portion (by decide) (by decide +kernel)
  have c65 : RangeOK 2 1 89 91 := portion (by decide) (by decide +kernel)
  have c66 : RangeOK 2 1 91 93 := portion (by decide) (by decide +kernel)
  have c67 : RangeOK 2 1 93 96 := portion (by decide) (by decide +kernel)
  have c68 : RangeOK 2 1 96 99 := portion (by decide) (by decide +kernel)
  have c69 : RangeOK 2 1 99 102 := portion (by decide) (by decide +kernel)
  have c70 : RangeOK 2 1 102 105 := portion (by decide) (by decide +kernel)
  have c71 : RangeOK 2 1 105 108 := portion (by decide) (by decide +kernel)
  have c72 : RangeOK 2 1 108 111 := portion (by decide) (by decide +kernel)
  have c73 : RangeOK 2 1 111 114 := portion (by decide) (by decide +kernel)
  have c74 : RangeOK 2 1 114 117 := portion (by decide) (by decide +kernel)
  have c75 : RangeOK 2 1 117 120 := portion (by decide) (by decide +kernel)
  have c76 : RangeOK 2 1 120 124 := portion (by decide) (by decide +kernel)
  have c77 : RangeOK 2 1 124 128 := portion (by decide) (by decide +kernel)
  have c78 : RangeOK 2 1 128 132 := portion (by decide) (by decide +kernel)
  have c79 : RangeOK 2 1 132 136 := portion (by decide) (by decide +kernel)
  have c80 : RangeOK 2 1 136 140 := portion (by decide) (by decide +kernel)
  have c81 : RangeOK 2 1 140 145 := portion (by decide) (by decide +kernel)
  have c82 : RangeOK 2 1 145 150 := portion (by decide) (by decide +kernel)
  have c83 : RangeOK 2 1 150 155 := portion (by decide) (by decide +kernel)
  have c84 : RangeOK 2 1 155 161 := portion (by decide) (by decide +kernel)
  have c85 : RangeOK 2 1 161 167 := portion (by decide) (by decide +kernel)
  have c86 : RangeOK 2 1 167 174 := portion (by decide) (by decide +kernel)
  have c87 : RangeOK 2 1 174 182 := portion (by decide) (by decide +kernel)
  have c88 : RangeOK 2 1 182 191 := portion (by decide) (by decide +kernel)
  have c89 : RangeOK 2 1 191 201 := portion (by decide) (by decide +kernel)
  have c90 : RangeOK 2 1 201 214 := portion (by decide) (by decide +kernel)
  have c91 : RangeOK 2 1 214 231 := portion (by decide) (by decide +kernel)
  have c92 : RangeOK 2 1 231 258 := portion (by decide) (by decide +kernel)
  have c93 : RangeOK 2 1 258 290 := portion (by decide) (by decide +kernel)
  have c94 : RangeOK 2 1 290 300 := portion (by decide) (by decide +kernel)
  have c95 : RangeOK 5 1 0 1 := portion (by decide) (by decide +kernel)
  have c96 : RangeOK 5 1 1 2 := portion (by decide) (by decide +kernel)
  have c97 : RangeOK 5 1 2 3 := portion (by decide) (by decide +kernel)
  have c98 : RangeOK 5 1 3 4 := portion (by decide) (by decide +kernel)
  have c99 : RangeOK 5 1 4 5 := portion (by decide) (by decide +kernel)
  have c100 : RangeOK 5 1 5 6 := portion (by decide) (by decide +kernel)
  have c101 : RangeOK 5 1 6 7 := portion (by decide) (by decide +kernel)
  have c102 : RangeOK 5 1 7 8 := portion (by decide) (by decide +kernel)
  have c103 : RangeOK 5 1 8 9 := portion (by decide) (by decide +kernel)
  have c104 : RangeOK 5 1 9 10 := portion (by decide) (by decide +kernel)
  have c105 : RangeOK 5 1 10 11 := portion (by decide) (by decide +kernel)
  have c106 : RangeOK 5 1 11 12 := portion (by decide) (by decide +kernel)
  have c107 : RangeOK 5 1 12 13 := portion (by decide) (by decide +kernel)
  have c108 : RangeOK 5 1 13 14 := portion (by decide) (by decide +kernel)
  have c109 : RangeOK 5 1 14 15 := portion (by decide) (by decide +kernel)
  have c110 : RangeOK 5 1 15 16 := portion (by decide) (by decide +kernel)
  have c111 : RangeOK 5 1 16 17 := portion (by decide) (by decide +kernel)
  have c112 : RangeOK 5 1 17 18 := portion (by decide) (by decide +kernel)
  have c113 : RangeOK 5 1 18 19 := portion (by decide) (by decide +kernel)
  have c114 : RangeOK 5 1 19 20 := portion (by decide) (by decide +kernel)
  have c115 : RangeOK 5 1 20 22 := portion (by decide) (by decide +kernel)
  have c116 : RangeOK 5 1 22 24 := portion (by decide) (by decide +kernel)
  have c117 : RangeOK 5 1 24 26 := portion (by decide) (by decide +kernel)
  have c118 : RangeOK 5 1 26 28 := portion (by decide) (by decide +kernel)
  have c119 : RangeOK 5 1 28 30 := portion (by decide) (by decide +kernel)
  have c120 : RangeOK 5 1 30 32 := portion (by decide) (by decide +kernel)
  have c121 : RangeOK 5 1 32 34 := portion (by decide) (by decide +kernel)
  have c122 : RangeOK 5 1 34 36 := portion (by decide) (by decide +kernel)
  have c123 : RangeOK 5 1 36 38 := portion (by decide) (by decide +kernel)
  have c124 : RangeOK 5 1 38 40 := portion (by decide) (by decide +kernel)
  have c125 : RangeOK 5 1 40 43 := portion (by decide) (by decide +kernel)
  have c126 : RangeOK 5 1 43 46 := portion (by decide) (by decide +kernel)
  have c127 : RangeOK 5 1 46 49 := portion (by decide) (by decide +kernel)
  have c128 : RangeOK 5 1 49 52 := portion (by decide) (by decide +kernel)
  have c129 : RangeOK 5 1 52 56 := portion (by decide) (by decide +kernel)
  have c130 : RangeOK 5 1 56 60 := portion (by decide) (by decide +kernel)
  have c131 : RangeOK 5 1 60 65 := portion (by decide) (by decide +kernel)
  have c132 : RangeOK 5 1 65 70 := portion (by decide) (by decide +kernel)
  have c133 : RangeOK 5 1 70 76 := portion (by decide) (by decide +kernel)
  have c134 : RangeOK 5 1 76 84 := portion (by decide) (by decide +kernel)
  have c135 : RangeOK 5 1 84 95 := portion (by decide) (by decide +kernel)
  have c136 : RangeOK 5 1 95 115 := portion (by decide) (by decide +kernel)
  have c137 : RangeOK 5 1 115 129 := portion (by decide) (by decide +kernel)
  have c138 : RangeOK 5 2 0 1 := portion (by decide) (by decide +kernel)
  have c139 : RangeOK 5 2 1 2 := portion (by decide) (by decide +kernel)
  have c140 : RangeOK 5 2 2 3 := portion (by decide) (by decide +kernel)
  have c141 : RangeOK 5 2 3 4 := portion (by decide) (by decide +kernel)
  have c142 : RangeOK 5 2 4 5 := portion (by decide) (by decide +kernel)
  have c143 : RangeOK 5 2 5 6 := portion (by decide) (by decide +kernel)
  have c144 : RangeOK 5 2 6 7 := portion (by decide) (by decide +kernel)
  have c145 : RangeOK 5 2 7 8 := portion (by decide) (by decide +kernel)
  have c146 : RangeOK 5 2 8 9 := portion (by decide) (by decide +kernel)
  have c147 : RangeOK 5 2 9 10 := portion (by decide) (by decide +kernel)
  have c148 : RangeOK 5 2 10 11 := portion (by decide) (by decide +kernel)
  have c149 : RangeOK 5 2 11 12 := portion (by decide) (by decide +kernel)
  have c150 : RangeOK 5 2 12 13 := portion (by decide) (by decide +kernel)
  have c151 : RangeOK 5 2 13 14 := portion (by decide) (by decide +kernel)
  have c152 : RangeOK 5 2 14 15 := portion (by decide) (by decide +kernel)
  have c153 : RangeOK 5 2 15 16 := portion (by decide) (by decide +kernel)
  have c154 : RangeOK 5 2 16 17 := portion (by decide) (by decide +kernel)
  have c155 : RangeOK 5 2 17 18 := portion (by decide) (by decide +kernel)
  have c156 : RangeOK 5 2 18 19 := portion (by decide) (by decide +kernel)
  have c157 : RangeOK 5 2 19 20 := portion (by decide) (by decide +kernel)
  have c158 : RangeOK 5 2 20 22 := portion (by decide) (by decide +kernel)
  have c159 : RangeOK 5 2 22 24 := portion (by decide) (by decide +kernel)
  have c160 : RangeOK 5 2 24 26 := portion (by decide) (by decide +kernel)
  have c161 : RangeOK 5 2 26 28 := portion (by decide) (by decide +kernel)
  have c162 : RangeOK 5 2 28 30 := portion (by decide) (by decide +kernel)
  have c163 : RangeOK 5 2 30 32 := portion (by decide) (by decide +kernel)
  have c164 : RangeOK 5 2 32 34 := portion (by decide) (by decide +kernel)
  have c165 : RangeOK 5 2 34 36 := portion (by decide) (by decide +kernel)
  have c166 : RangeOK 5 2 36 38 := portion (by decide) (by decide +kernel)
  have c167 : RangeOK 5 2 38 40 := portion (by decide) (by decide +kernel)
  have c168 : RangeOK 5 2 40 43 := portion (by decide) (by decide +kernel)
  have c169 : RangeOK 5 2 43 46 := portion (by decide) (by decide +kernel)
  have c170 : RangeOK 5 2 46 49 := portion (by decide) (by decide +kernel)
  have c171 : RangeOK 5 2 49 52 := portion (by decide) (by decide +kernel)
  have c172 : RangeOK 5 2 52 56 := portion (by decide) (by decide +kernel)
  have c173 : RangeOK 5 2 56 60 := portion (by decide) (by decide +kernel)
  have c174 : RangeOK 5 2 60 65 := portion (by decide) (by decide +kernel)
  have c175 : RangeOK 5 2 65 70 := portion (by decide) (by decide +kernel)
  have c176 : RangeOK 5 2 70 76 := portion (by decide) (by decide +kernel)
  have c177 : RangeOK 5 2 76 84 := portion (by decide) (by decide +kernel)
  have c178 : RangeOK 5 2 84 95 := portion (by decide) (by decide +kernel)
  have c179 : RangeOK 5 2 95 115 := portion (by decide) (by decide +kernel)
  have c180 : RangeOK 5 2 115 129 := portion (by decide) (by decide +kernel)
  intro n
  exact ⟨all_hits n, fun h => locate h.1 h.2
    (joinPortion (joinPortion (joinPortion (joinPortion (joinPortion (joinPortion c0 c1) (joinPortion c2 (joinPortion c3 c4))) (joinPortion (joinPortion c5 (joinPortion c6 c7)) (joinPortion c8 (joinPortion c9 c10)))) (joinPortion (joinPortion (joinPortion c11 (joinPortion c12 c13)) (joinPortion c14 (joinPortion c15 c16))) (joinPortion (joinPortion c17 (joinPortion c18 c19)) (joinPortion c20 (joinPortion c21 c22))))) (joinPortion (joinPortion (joinPortion (joinPortion c23 (joinPortion c24 c25)) (joinPortion c26 (joinPortion c27 c28))) (joinPortion (joinPortion c29 (joinPortion c30 c31)) (joinPortion c32 (joinPortion c33 c34)))) (joinPortion (joinPortion (joinPortion c35 (joinPortion c36 c37)) (joinPortion c38 (joinPortion c39 c40))) (joinPortion (joinPortion c41 (joinPortion c42 c43)) (joinPortion c44 (joinPortion c45 c46)))))) (joinPortion (joinPortion (joinPortion (joinPortion (joinPortion c47 (joinPortion c48 c49)) (joinPortion c50 (joinPortion c51 c52))) (joinPortion (joinPortion c53 (joinPortion c54 c55)) (joinPortion c56 (joinPortion c57 c58)))) (joinPortion (joinPortion (joinPortion c59 (joinPortion c60 c61)) (joinPortion c62 (joinPortion c63 c64))) (joinPortion (joinPortion c65 (joinPortion c66 c67)) (joinPortion c68 (joinPortion c69 c70))))) (joinPortion (joinPortion (joinPortion (joinPortion c71 (joinPortion c72 c73)) (joinPortion c74 (joinPortion c75 c76))) (joinPortion (joinPortion c77 (joinPortion c78 c79)) (joinPortion c80 (joinPortion c81 c82)))) (joinPortion (joinPortion (joinPortion c83 (joinPortion c84 c85)) (joinPortion c86 (joinPortion c87 c88))) (joinPortion (joinPortion c89 (joinPortion c90 c91)) (joinPortion c92 (joinPortion c93 c94)))))))
    (joinPortion (joinPortion (joinPortion (joinPortion (joinPortion c95 c96) (joinPortion c97 (joinPortion c98 c99))) (joinPortion (joinPortion c100 c101) (joinPortion c102 (joinPortion c103 c104)))) (joinPortion (joinPortion (joinPortion c105 c106) (joinPortion c107 (joinPortion c108 c109))) (joinPortion (joinPortion c110 (joinPortion c111 c112)) (joinPortion c113 (joinPortion c114 c115))))) (joinPortion (joinPortion (joinPortion (joinPortion c116 c117) (joinPortion c118 (joinPortion c119 c120))) (joinPortion (joinPortion c121 (joinPortion c122 c123)) (joinPortion c124 (joinPortion c125 c126)))) (joinPortion (joinPortion (joinPortion c127 c128) (joinPortion c129 (joinPortion c130 c131))) (joinPortion (joinPortion c132 (joinPortion c133 c134)) (joinPortion c135 (joinPortion c136 c137))))))
    (joinPortion (joinPortion (joinPortion (joinPortion (joinPortion c138 c139) (joinPortion c140 (joinPortion c141 c142))) (joinPortion (joinPortion c143 c144) (joinPortion c145 (joinPortion c146 c147)))) (joinPortion (joinPortion (joinPortion c148 c149) (joinPortion c150 (joinPortion c151 c152))) (joinPortion (joinPortion c153 (joinPortion c154 c155)) (joinPortion c156 (joinPortion c157 c158))))) (joinPortion (joinPortion (joinPortion (joinPortion c159 c160) (joinPortion c161 (joinPortion c162 c163))) (joinPortion (joinPortion c164 (joinPortion c165 c166)) (joinPortion c167 (joinPortion c168 c169)))) (joinPortion (joinPortion (joinPortion c170 c171) (joinPortion c172 (joinPortion c173 c174))) (joinPortion (joinPortion c175 (joinPortion c176 c177)) (joinPortion c178 (joinPortion c179 c180))))))⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380070.main := by
  intro h₁ h₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp (no_member h₁ h₂)
  apply ((Set.finite_Iio N).image sp).subset
  rintro m ⟨n,hn,rfl,hz,hd⟩
  exact ⟨n,lt_of_not_ge (fun h => hN n h ⟨hn,hz,hd⟩),rfl⟩

end OMA.R_oeis_a380070_R1
