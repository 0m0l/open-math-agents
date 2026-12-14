import OMAReductions.R_oeis_a401168_R2

namespace A401168H1

/- At each dyadic endpoint, bound cosh by summing the first 140 Taylor
   terms on an integer grid of scale 2^1536. Round each term outwards.
   Past the cutoff, successive terms decrease by a factor at most 1/2. -/

def aaP : ℕ := 23095926624152882442482666416319897319108568402625631362898580602088372446668688991035241923344818641172563323187379439718772664656472434031871374109932970330219867815911881831695920198556126916336079667209435284079046884498704203228683645661509697349937535268899336104245736979757247305393380839071879727293349980744321757923055837446429890359799319887552016421934459623931054878296266979006541216650055388342007454273602268914909484362171347356131064
def aaM : ℕ := 2^1500

private noncomputable def aaCoshTerm (x : ℝ) (n : ℕ) := x^(2*n)/((2*n).factorial:ℝ)

private theorem aaCoshTermStep (x : ℝ) (n : ℕ) :
    aaCoshTerm x (n+1) = aaCoshTerm x n * (x^2 / ((2*(n:ℝ)+1)*(2*n+2))) := by
  dsimp [aaCoshTerm]
  rw [show 2*(n+1) = (2*n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  rw [show 2*n+1+1 = 2*n+2 by omega, pow_add]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem aaCoshBounds (N : ℕ) (hN : 1 ≤ N) (x : ℝ) (hx : 0 < x) (hx2 : x < 2) :
    (∑ j ∈ Finset.range N, x^(2*j)/((2*j).factorial:ℝ)) ≤ Real.cosh x ∧
    Real.cosh x ≤ (∑ j ∈ Finset.range N, x^(2*j)/((2*j).factorial:ℝ)) +
      2 * (x^(2*N)/((2*N).factorial:ℝ)) := by
  let r := x^2 / ((2*(N:ℝ)+1)*(2*N+2))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hr' : r ≤ 1/2 := by
    dsimp [r]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ (2*(N:ℝ)+5) by positivity),
      mul_nonneg (sub_nonneg.mpr hx2.le) (show 0 ≤ 2+x by linarith), hn]
  have pos (i : ℕ) : 0 ≤ aaCoshTerm x i := by dsimp [aaCoshTerm]; positivity
  have dom (i : ℕ) : aaCoshTerm x (i+N) ≤ aaCoshTerm x N*r^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i+1+N = (i+N)+1 by omega, aaCoshTermStep, pow_succ r i, ← mul_assoc]
      apply mul_le_mul ih _ (by positivity) (by positivity [pos N])
      dsimp [r]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      push_cast
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) i]
  have hs : HasSum (aaCoshTerm x) (Real.cosh x) := Real.hasSum_cosh x
  have htail := (hasSum_nat_add_iff' N).mpr hs
  have hgeom := (hasSum_geometric_of_lt_one hr (show r < 1 by linarith)).mul_left (aaCoshTerm x N)
  have hbound := hasSum_le dom htail hgeom
  have hinv : (1-r)⁻¹ ≤ 2 := by rw [← one_div, div_le_iff₀ (by linarith)]; linarith
  have hbound' := hbound.trans (mul_le_mul_of_nonneg_left hinv (pos N))
  constructor
  · exact sum_le_hasSum (Finset.range N) (fun j _ => pos j) hs
  · change Real.cosh x ≤ _ + 2 * aaCoshTerm x N
    dsimp only [aaCoshTerm] at hbound' ⊢
    linarith only [hbound']

theorem aaCoshStep (x : ℝ) (j : ℕ) :
    x^(2*(j+1))/((2*(j+1)).factorial:ℝ) =
      (x^(2*j)/((2*j).factorial:ℝ)) * x^2 / ((2*(j:ℝ)+1)*(2*(j:ℝ)+2)) := by
  simpa only [aaCoshTerm, mul_div_assoc] using aaCoshTermStep x j

private theorem aaCoshToLog {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hlo : Real.cosh (2*l) < 2) (hhi : 2 < Real.cosh (2*u)) :
    l < Real.log (2+Real.sqrt 3)/2 ∧ Real.log (2+Real.sqrt 3)/2 < u := by
  have hbase : 0 < 2+Real.sqrt 3 := by positivity
  have hlog : 0 ≤ Real.log (2+Real.sqrt 3) := Real.log_nonneg (by linarith [Real.sqrt_nonneg 3])
  have hid : Real.cosh (Real.log (2+Real.sqrt 3)) = 2 := by
    rw [Real.cosh_log hbase]
    field_simp
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hleft := Real.cosh_lt_cosh.mp (hlo.trans_eq hid.symm)
  have hright := Real.cosh_lt_cosh.mp (hid.trans_lt hhi)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*l), abs_of_nonneg hlog] at hleft
  rw [abs_of_nonneg hlog, abs_of_nonneg (by positivity : 0 ≤ 2*u)] at hright
  constructor <;> linarith
private def aaS : ℕ := 2^1536
private def aaDen (m j : ℕ) := m^2 * ((2*j+1)*(2*j+2))

private def aaEval (s m p c : ℕ) : ℕ → ℕ × ℕ
  | 0 => (s, 0)
  | j+1 =>
    let (b, a) := aaEval s m p c j
    (b*p^2 / aaDen m j + c, a+b)

private theorem aaDivBounds (y p d : ℕ) (hd : 0 < d) :
    ((y*p^2/d:ℕ):ℝ) ≤ (y:ℝ)*p^2/d ∧ (y:ℝ)*p^2/d ≤ ((y*p^2/d+1:ℕ):ℝ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self (y*p^2) d
  · rw [div_le_iff₀ hd', mul_comm _ (d:ℝ)]
    exact_mod_cast (Nat.lt_mul_div_succ (y*p^2) hd).le

private theorem aaEvalBounds (s m p : ℕ) (hm : 0 < m) (f : ℕ → ℝ)
    (hz : f 0 = s) (hf : ∀ j, f (j+1) = f j * p^2 / aaDen m j) (j : ℕ) :
    ((aaEval s m p 0 j).1:ℝ) ≤ f j ∧ f j ≤ ((aaEval s m p 1 j).1:ℝ) ∧
    ((aaEval s m p 0 j).2:ℝ) ≤ ∑ i ∈ Finset.range j, f i ∧
    (∑ i ∈ Finset.range j, f i) ≤ ((aaEval s m p 1 j).2:ℝ) := by
  induction j with
  | zero => simp [aaEval, hz]
  | succ j ih =>
    rcases ih with ⟨htl, htu, hsl, hsu⟩
    have hd : 0 < aaDen m j := by unfold aaDen; positivity
    have hd' : (0:ℝ) ≤ aaDen m j := by positivity
    have hp' : (0:ℝ) ≤ (p:ℝ)^2 := sq_nonneg _
    simp only [aaEval, Nat.add_zero, Nat.cast_add, Finset.sum_range_succ]
    refine ⟨?_, ?_, add_le_add hsl htl, add_le_add hsu htu⟩
    · rw [hf]
      exact (aaDivBounds _ p _ hd).1.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htl hp') hd')
    · rw [hf]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htu hp') hd').trans
        (by exact_mod_cast (aaDivBounds _ p _ hd).2)

private theorem aaEnclose (s m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hp' : p < 2*m)
    (n : ℕ) (hn : 1 ≤ n) :
    ((aaEval s m p 0 n).2:ℝ) ≤ (s:ℝ)*Real.cosh ((p:ℝ)/m) ∧
    (s:ℝ)*Real.cosh ((p:ℝ)/m) ≤ (((aaEval s m p 1 n).2 + 2*(aaEval s m p 1 n).1:ℕ):ℝ) := by
  let x : ℝ := (p:ℝ)/m
  let t (j : ℕ) := x^(2*j)/((2*j).factorial:ℝ)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < x := by dsimp [x]; positivity
  have hsmall : x < 2 := (div_lt_iff₀ hm').mpr (by exact_mod_cast hp')
  have hstep (j : ℕ) : (s:ℝ)*t (j+1) = s*t j * p^2/aaDen m j := by
    dsimp only [t]
    rw [aaCoshStep]
    dsimp only [x, aaDen]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have he := aaEvalBounds s m p hm (fun j => (s:ℝ)*t j) (by simp [t]) hstep n
  have hb := aaCoshBounds n hn x hpos hsmall
  change (∑ j ∈ Finset.range n, t j) ≤ Real.cosh x ∧ Real.cosh x ≤ _ + 2*t n at hb
  rw [← Finset.mul_sum] at he
  constructor
  · exact he.2.2.1.trans (mul_le_mul_of_nonneg_left hb.1 (by positivity))
  · have ha := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ (s:ℝ) by positivity)
    push_cast
    linarith only [ha, he.2.2.2, he.2.1]

private theorem aaDyadic (p : ℕ) : (((2*p:ℕ):ℝ)/aaM) = 2*((p:ℝ)/aaM) := by
  push_cast
  ring

theorem aa_bounds : (aaP:ℝ)/aaM < Real.log (2+Real.sqrt 3)/2 ∧
    Real.log (2+Real.sqrt 3)/2 < ((aaP+1:ℕ):ℝ)/aaM := by
  have hm : 0 < aaM := by decide +kernel
  have hs : (0:ℝ) < aaS := by exact_mod_cast (show 0 < aaS by decide +kernel)
  have hu := (aaEnclose aaS aaM (2*aaP) hm (by decide +kernel) (by decide +kernel) 140 (by decide)).2
  have hl := (aaEnclose aaS aaM (2*(aaP+1)) hm (by decide +kernel) (by decide +kernel) 140 (by decide)).1
  have huv : (aaEval aaS aaM (2*aaP) 1 140).2 + 2*(aaEval aaS aaM (2*aaP) 1 140).1 < 2*aaS := by decide +kernel
  have hlv : 2*aaS < (aaEval aaS aaM (2*(aaP+1)) 0 140).2 := by decide +kernel
  have upCast (a b : ℕ) (h : a < 2*b) : (a:ℝ) < (b:ℝ)*2 := by
    rw [mul_comm]
    exact_mod_cast h
  have loCast (a b : ℕ) (h : 2*b < a) : (b:ℝ)*2 < (a:ℝ) := by
    rw [mul_comm]
    exact_mod_cast h
  have hur : (((aaEval aaS aaM (2*aaP) 1 140).2 + 2*(aaEval aaS aaM (2*aaP) 1 140).1:ℕ):ℝ) < (aaS:ℝ)*2 := upCast _ _ huv
  have hlr : (aaS:ℝ)*2 < ((aaEval aaS aaM (2*(aaP+1)) 0 140).2:ℝ) := loCast _ _ hlv
  rw [aaDyadic] at hu hl
  have nonneg (p : ℕ) : 0 ≤ (p:ℝ)/aaM :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact aaCoshToLog (nonneg aaP) (nonneg (aaP+1))
    ((mul_lt_mul_iff_right₀ hs).mp (hu.trans_lt hur)) ((mul_lt_mul_iff_right₀ hs).mp (hlr.trans_le hl))
/- A common Euclidean quotient of the endpoints determines the floor
   throughout the open interval. Inverting the fractional part swaps
   its endpoints. The four natural accumulators give the convergent. -/

def aaRows (p b q d : ℕ) : List ℕ → List ℚ
  | [] => []
  | a :: t => ((p*a+b : ℕ) : ℚ)/(q*a+d : ℕ) :: aaRows (p*a+b) p (q*a+d) q t

def aaValid (ln ld un ud : ℕ) : List ℕ → Bool
  | [] => true
  | a :: t =>
    decide (a*ld < ln ∧ a*ud < un ∧ un ≤ (a+1)*ud) &&
    aaValid ud (un-a*ud) ld (ln-a*ld) t

private theorem aa_cnonneg (i : ℕ) {x : ℝ} (h : 0 ≤ x) : 0 ≤ x.convergent i := by
  induction i generalizing x with
  | zero =>
    rw [Real.convergent_zero]
    exact_mod_cast Int.floor_nonneg.mpr h
  | succ i ih =>
    rw [Real.convergent_succ]
    exact add_nonneg (by exact_mod_cast Int.floor_nonneg.mpr h)
      (inv_nonneg.mpr (ih (inv_nonneg.mpr (Int.fract_nonneg _))))

private theorem aa_cpos (i : ℕ) {x : ℝ} (h : 1 ≤ x) : 0 < x.convergent i := by
  have hf : (1:ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using h)
  have hp : (0:ℚ) < ⌊x⌋ := by exact_mod_cast (by omega : (0:ℤ) < ⌊x⌋)
  cases i with
  | zero => exact hp
  | succ i =>
    exact add_pos_of_pos_of_nonneg hp (inv_nonneg.mpr (aa_cnonneg i (inv_nonneg.mpr (Int.fract_nonneg _))))

private def aaApply (p b q d : ℕ) (r : ℚ) : ℚ := (p*r+b)/(q*r+d)

private theorem aaApply_step (p b q d a : ℕ) (r : ℚ) (hr : r ≠ 0) :
    aaApply p b q d (a+r⁻¹) = aaApply (p*a+b) p (q*a+d) q r := by
  dsimp [aaApply]
  push_cast
  have line (s t : ℚ) : s*(a+r⁻¹)+t = ((s*a+t)*r+s)/r := by
    field_simp
    ring
  rw [line, line, div_div_div_comm, div_self hr, div_one]

private theorem aa_mem (digits : List ℕ) (ln ld un ud p b q d k : ℕ) (x : ℝ)
    (valid : aaValid ln ld un ud digits = true)
    (hd : 0 < ld) (hd' : 0 < ud)
    (lower : (ln : ℝ) < x*ld) (upper : x*ud < (un : ℝ))
    (hk : k < digits.length) :
    aaApply p b q d (x.convergent k) ∈ aaRows p b q d digits := by
  induction digits generalizing ln ld un ud p b q d k x with
  | nil => simp at hk
  | cons a t ih =>
    simp only [aaValid, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨hal, hau, huk⟩, vt⟩ := valid
    have hld : 0 < (ld:ℝ) := by exact_mod_cast hd
    have hud : 0 < (ud:ℝ) := by exact_mod_cast hd'
    have hl : (a:ℝ) < x := by
      apply (lt_of_mul_lt_mul_right (a := (ld:ℝ)) ?_ hld.le)
      exact (show (a:ℝ)*ld < ln by exact_mod_cast hal).trans lower
    have hu : x < (a:ℝ)+1 := by
      apply (lt_of_mul_lt_mul_right (a := (ud:ℝ)) ?_ hud.le)
      exact upper.trans_le (by exact_mod_cast huk)
    have hf : ⌊x⌋ = (a:ℤ) := Int.floor_eq_iff.mpr (by simpa using And.intro hl.le hu)
    cases k with
    | zero =>
      apply List.mem_cons.mpr
      left
      rw [Real.convergent_zero, hf]
      simp [aaApply]
    | succ k =>
      have hfr : Int.fract x = x-a := by simp [Int.fract, hf]
      have hr : 0 < x-(a:ℝ) := sub_pos.mpr hl
      have hone : 1 ≤ (x-(a:ℝ))⁻¹ := by
        rw [← one_div, le_div_iff₀ hr]
        linarith
      have lo : (ud:ℝ) < (x-(a:ℝ))⁻¹*(un-a*ud : ℕ) := by
        rw [inv_mul_eq_div, lt_div_iff₀ hr, Nat.cast_sub hau.le]
        push_cast
        nlinarith only [upper]
      have hi : (x-(a:ℝ))⁻¹*(ln-a*ld : ℕ) < (ld:ℝ) := by
        rw [inv_mul_eq_div, div_lt_iff₀ hr, Nat.cast_sub hal.le]
        push_cast
        nlinarith only [lower]
      have hm := ih ud (un-a*ud) ld (ln-a*ld) (p*a+b) p (q*a+d) q k
        (x-(a:ℝ))⁻¹ vt (Nat.sub_pos_of_lt hau) (Nat.sub_pos_of_lt hal) lo hi
        (by simpa using hk)
      apply List.mem_cons_of_mem
      rw [Real.convergent_succ, hf, hfr, Int.cast_natCast, aaApply_step _ _ _ _ _ _ (aa_cpos k hone).ne']
      exact hm

theorem aa_convs {digits : List ℕ} {ln ld un ud k : ℕ} {x : ℝ}
    (valid : aaValid ln ld un ud digits = true)
    (hd : 0 < ld) (hd' : 0 < ud)
    (lower : (ln:ℝ)/ld < x) (upper : x < (un:ℝ)/ud)
    (hk : k < digits.length) :
    x.convergent k ∈ aaRows 1 0 0 1 digits := by
  simpa [aaApply] using aa_mem digits ln ld un ud 1 0 0 1 k x valid hd hd'
    ((div_lt_iff₀ (by exact_mod_cast hd)).mp lower)
    ((lt_div_iff₀ (by exact_mod_cast hd')).mp upper) hk

/- Write the odd square as q*m. Test multipliers s in increasing order.
   If 4*(lo-f)*(q*s)^2 is still too small, certify that q*s is not a
   square. Once the bound holds for s, it holds for every larger m. -/

private def aaScan (q : ℕ) (g d : ℤ) (s : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    decide (d ≤ g * (s : ℤ)^2) ||
      (decide ((q*s).sqrt ^ 2 ≠ q*s) && aaScan q g d (s+1) fuel)

private theorem aaScan_sound {q y m : ℕ} {g d : ℤ} (hd : 0 < d)
    (hm : q*m = y^2) {fuel s : ℕ} (hs : s ≤ m)
    (h : aaScan q g d s fuel = true) : d ≤ g * (m : ℤ)^2 := by
  induction fuel generalizing s with
  | zero => simp [aaScan] at h
  | succ fuel ih =>
    simp only [aaScan, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨hne, h⟩
    · have hg : 0 ≤ g := by
        by_contra! hneg
        have := mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg (s : ℤ))
        omega
      apply h.trans
      gcongr
    · apply ih (s := s+1) _ h
      apply Nat.succ_le_of_lt
      apply lt_of_le_of_ne hs
      rintro rfl
      simp [hm, Nat.sqrt_eq'] at hne

private def aaGood (lo hi f : ℚ) : Bool :=
  decide (hi ≤ f) || decide (2 ∣ f.den) ||
    aaScan f.den (4 * (lo.num * f.den - f.num * lo.den) * f.den) lo.den 1 32

private theorem aaGood_sound {lo hi f : ℚ} {a : ℝ} (hl : (lo:ℝ) < a)
    (hu : a < (hi:ℝ)) (ok : aaGood lo hi f = true) (n : ℕ)
    (hf : (f:ℝ) ≤ a) (hd : f.den ∣ (2*n+1)^2) :
    1 / (4 * (((2*n+1)^2 : ℕ) : ℝ)^2) ≤ a - f := by
  simp only [aaGood, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (h | h) | h
  · have h' : (hi:ℝ) ≤ (f:ℝ) := by exact_mod_cast h
    linarith
  · have he := dvd_trans h hd
    exact False.elim (Nat.two_not_dvd_two_mul_add_one n (Nat.prime_two.dvd_of_dvd_pow he))
  obtain ⟨m, hm⟩ := hd
  have hm_pos : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
  have hD : 0 < lo.den := lo.den_pos
  have bound := aaScan_sound (q := f.den) (m := m) (y := 2*n+1)
    (by exact_mod_cast hD) hm.symm hm_pos h
  have boundR : (lo.den : ℝ) ≤
      4 * ((lo.num:ℝ) * (f.den:ℝ) - (f.num:ℝ) * (lo.den:ℝ)) * (f.den:ℝ) * (m:ℝ)^2 := by
    exact_mod_cast bound
  apply le_trans _ (sub_le_sub_right hl.le (f:ℝ))
  rw [hm, Nat.cast_mul]
  have hq : (0:ℝ) < (f.den:ℝ) := by exact_mod_cast f.den_pos
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm_pos
  have hDR : (0:ℝ) < (lo.den:ℝ) := by exact_mod_cast hD
  apply (div_le_iff₀ (by positivity)).mpr
  rw [Rat.cast_def lo, Rat.cast_def f]
  field_simp
  convert boundR using 1
  ring

set_option maxRecDepth 4096 in
private def aaDigits : List ℕ :=
  [0, 1, 1, 1, 12, 1, 9, 2, 1, 1, 6, 1, 1, 4, 1, 1, 5, 4, 1, 11, 8, 2, 19, 1,
   2, 4, 1, 2, 1, 1, 13, 2, 1, 6, 5, 1, 3, 9, 3, 3, 1, 2, 1, 2, 10, 1, 1, 2,
   1, 1, 2, 7, 8, 1, 3, 1, 1, 7, 22, 1, 12, 1, 3, 1, 2, 1, 2, 33, 1, 1, 3, 1,
   1, 1, 2, 3434, 37, 1, 10, 2, 1, 6, 1, 4, 1, 5, 1, 1, 1, 2, 2, 8, 1, 6, 2, 4,
   2, 30, 2, 1, 1, 3, 3, 1, 11, 1, 1, 1, 4, 11, 2, 1, 9, 1, 1, 3, 2, 24, 1, 10,
   1, 3, 2, 1, 4, 2, 3, 5, 4, 7, 1, 1, 1, 3, 3, 1, 2, 4, 11, 1, 43, 2, 3, 1,
   2, 3, 1, 1, 1, 2, 1, 3, 1, 2, 1, 2, 1, 2, 3, 77, 1, 4, 1, 5, 1, 2, 7, 3,
   1, 8, 1, 5, 1, 1, 1, 1, 36, 3, 2, 1, 1, 1, 4, 7, 1, 1, 99, 2, 2, 2, 1, 1,
   1, 43, 4, 2, 1, 6, 4, 18, 1, 1, 3, 1, 1, 18, 2, 3, 1, 5, 3, 3, 1, 4, 2, 1,
   2, 1, 1, 1, 2, 1, 1, 4, 1, 2, 8, 1, 2, 1, 2, 23, 1, 3, 2, 2, 1, 1, 1, 5,
   1, 9, 2, 3, 6, 1, 26, 2, 3, 1, 2, 2, 1, 2, 1, 3, 7, 1, 15, 1, 1, 5, 1, 309,
   2, 2, 4, 6, 1, 2, 1, 2, 1, 30, 50, 1, 1, 2, 22, 1, 5, 1, 2, 21, 2, 6, 1, 3,
   11, 2, 13, 6, 2, 10, 1, 8, 1, 1, 2, 1, 22, 2, 10, 1, 209, 3, 1, 12, 1, 21, 5, 2,
   2, 1, 1, 3, 2, 7, 1, 9, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 2, 1, 4, 1, 40,
   64, 2, 11, 1, 7, 3, 78, 1, 1, 3, 5, 16, 2, 2, 2, 43, 5, 2, 25, 1, 36, 2, 1, 5,
   2, 5, 2, 24, 3, 2, 4, 5, 171, 1, 4, 3, 2, 16, 1, 1, 2, 16, 6, 2, 32, 4, 1, 1,
   2, 44, 1, 2, 3, 23, 3, 3]

/- The Euclidean remainders of the two dyadic endpoints give the same digits. -/
set_option maxRecDepth 20000 in
private theorem aaTableValid : aaValid aaP aaM (aaP+1) aaM aaDigits = true := by
  decide +kernel

private def aaLo : ℚ := aaP / (aaM : ℚ)
private def aaHi : ℚ := (aaP + 1 : ℕ) / (aaM : ℚ)

/- Each row is above the upper endpoint, has even denominator, or passes the square test. -/
set_option maxRecDepth 20000 in
private theorem aaTableGood : (aaRows 1 0 0 1 aaDigits).all (aaGood aaLo aaHi) = true := by
  decide +kernel

private theorem aaDigitsLength : aaDigits.length = 392 := by decide +kernel

private theorem aaFinish (p m : ℕ) (a : ℝ) (ds : List ℕ)
    (hm : 0 < m) (hl : (p:ℝ)/m < a) (hu : a < ((p+1:ℕ):ℝ)/m)
    (hv : aaValid p m (p+1) m ds = true)
    (hg : (aaRows 1 0 0 1 ds).all (aaGood ((p:ℚ)/m) (((p+1:ℕ):ℚ)/m)) = true)
    (hlen : ds.length = 392)
    (index : ℕ) (hi : index < 390) (n : ℕ) (_hn : 0 < n)
    (hf : (a.convergent index : ℝ) ≤ a) (hd : (a.convergent index).den ∣ (2*n+1)^2) :
    1 / (4 * (((2*n+1)^2:ℕ):ℝ)^2) ≤ a - (a.convergent index:ℝ) := by
  have hk : index < ds.length := by omega
  have row := aa_convs (x := a) (k := index) hv hm hm hl hu hk
  have good := List.all_eq_true.mp hg (a.convergent index) row
  exact aaGood_sound (lo := (p:ℚ)/m) (hi := ((p+1:ℕ):ℚ)/m) (a := a) (f := a.convergent index)
    (by simpa only [Rat.cast_div, Rat.cast_natCast] using hl)
    (by simpa only [Rat.cast_div, Rat.cast_natCast] using hu) good n hf hd

end A401168H1

open A401168H1

theorem OMA.solution : OMA.R_oeis_a401168_R2.H1 := by
  exact aaFinish aaP aaM _ aaDigits (by decide +kernel) aa_bounds.1 aa_bounds.2
    aaTableValid aaTableGood aaDigitsLength
