import OMAStatements.S_oeis_a331042

-- Credit: @para1lel
-- The divisor substitution and the ceiling-product case build on desk notes by
-- @nijv and @wzwzwz9394. The reduced slope below avoids any assumption that the
-- 2-adic order of x + y depends only on xy.

namespace OMA.R_oeis_a331042_R1
open OMA.S_oeis_a331042

private lemma radii {a b : ℕ} (hb : 0 < b) {i j k x y z : ℕ}
    (hi : 0 < i) (hx : x + k = i + j) (hy : y + j = i + k) (hz : z + i = j + k) :
    r2 (i,j,k) = (a : ℚ) / (4*b) ↔ b * (x*y) * z = a * (x+y+z) := by
  have p : i + j + k = x + y + z := by omega
  have h : 0 < x + y + z := by omega
  have e₁ : ((i + j + k : ℕ) : ℚ) - 2*i = z := by
    push_cast; linarith only [show (z : ℚ) + i = j + k by exact_mod_cast hz]
  have e₂ : ((i + j + k : ℕ) : ℚ) - 2*j = y := by
    push_cast; linarith only [show (y : ℚ) + j = i + k by exact_mod_cast hy]
  have e₃ : ((i + j + k : ℕ) : ℚ) - 2*k = x := by
    push_cast; linarith only [show (x : ℚ) + k = i + j by exact_mod_cast hx]
  unfold r2
  dsimp only
  rw [e₁, e₂, e₃, p, div_eq_div_iff (by positivity) (by positivity)]
  have t : (b : ℚ) * (x*y) * z = a * ((x+y+z : ℕ) : ℚ) ↔
      b * (x*y) * z = a * (x+y+z) := by norm_cast
  rw [← t]
  constructor <;> intro he <;> linarith only [he]

private lemma triangle_count {a b : ℕ} (hb : 0 < b) (T : Set (ℕ × ℕ × ℕ))
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x % 2 = y % 2 ∧
      x % 2 = z % 2 ∧ b * (x*y) * z = a * (x+y+z)) :
    T.ncard = cnt ((a : ℚ) / (4*b)) := by
  refine Set.ncard_congr (fun ⟨x,y,z⟩ _ => ((x+y)/2,(x+z)/2,(y+z)/2)) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ ht
    obtain ⟨_, _, _, _, _, he⟩ := (hT x y z).mp ht
    have ht' := (hT x y z).mp ht
    refine ⟨by unfold IsTri; dsimp only; omega, (radii (x:=x) (y:=y) (z:=z) hb ?_ ?_ ?_ ?_).mpr he⟩ <;> omega
  · rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h h' he
    rw [hT] at h h'
    simp only [Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨i,j,k⟩ ⟨ht,hr⟩
    unfold IsTri at ht
    dsimp only at ht
    refine ⟨(i+j-k,i+k-j,j+k-i), (hT _ _ _).mpr ⟨by omega, by omega, by omega,
      by omega, by omega, (radii hb (by omega) (by omega) (by omega) (by omega)).mp hr⟩, ?_⟩
    simp only [Prod.mk.injEq]
    omega

private lemma bounds {a b x y z : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : x ≤ y)
    (hz : y ≤ z) (he : b * (x*y) * z = a * (x+y+z)) :
    a < b * (x*y) ∧ b * (x*y) ≤ 3*a := by
  have zpos : 0 < z := by omega
  constructor
  · exact Nat.lt_of_mul_lt_mul_right (by rw [he]; exact Nat.mul_lt_mul_of_pos_left (by omega) ha :
      a * z < b * (x*y) * z)
  · apply Nat.le_of_mul_le_mul_right _ zpos
    rw [he, show 3*a*z = a*(3*z) by ring]
    exact Nat.mul_le_mul_left _ (by omega)

private lemma unique_last {a b x y z w : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : x ≤ y)
    (hz : y ≤ z) (he : b * (x*y) * z = a * (x+y+z))
    (hf : b * (x*y) * w = a * (x+y+w)) : z = w := by
  have hp := (bounds ha hx hy hz he).1
  apply Nat.eq_of_mul_eq_mul_left (show 0 < b * (x*y) - a by omega)
  rw [Nat.sub_mul, Nat.sub_mul, he, hf, mul_add a (x+y), mul_add a (x+y)]
  omega

private lemma factors {a b x y z d e : ℕ} (hb : 0 < b) (hx : 0 < x)
    (h₁ : b*x*y = a+d) (h₂ : b*x*z = a+e) :
    d*e = a*(a+b*x*x) ↔ b * (x*y) * z = a * (x+y+z) := by
  have f : d*e + b*x*(a*(x+y+z)) = a*(a+b*x*x) + b*x*(b*(x*y)*z) := by
    have h₃ := congrArg (fun n : ℕ => n * (b*x*z)) h₁
    have h₄ := congrArg (fun n : ℕ => n * d) h₂
    have h₅ := congrArg (fun n : ℕ => n * a) h₁
    linarith only [h₃, h₄, h₅]
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b*x by positivity)
    omega
  · intro h
    rw [h] at f
    omega

private lemma divisor_count {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (T : Set (ℕ × ℕ × ℕ))
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x % 2 = y % 2 ∧
      x % 2 = z % 2 ∧ b * (x*y) * z = a * (x+y+z)) :
    T.Finite ∧ T.ncard = (fun a b : ℕ => ((Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
    (a * (a + b * x * x)).divisors.filter fun d =>
      let e := a * (a + b * x * x) / d
      let y := (a + d) / (b * x)
      let z := (a + e) / (b * x)
      b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
        x % 2 = y % 2 ∧ x % 2 = z % 2).card) a b := by
  let F : Finset ((_ : ℕ) × ℕ) := (Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
    (a * (a + b * x * x)).divisors.filter fun d =>
      let e := a * (a + b * x * x) / d
      let y := (a + d) / (b * x)
      let z := (a + e) / (b * x)
      b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
        x % 2 = y % 2 ∧ x % 2 = z % 2
  let f : ℕ × ℕ × ℕ → (_ : ℕ) × ℕ := fun ⟨x,y,_⟩ => ⟨x, b*x*y-a⟩
  have maps : Set.MapsTo f T ↑F := by
    rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz,hxy,hxz,he⟩ := (hT _ _ _).mp h
    obtain ⟨hl,hu⟩ := bounds ha hx hy hz he
    rw [← mul_assoc] at hl hu
    have hl' := hl.trans_le (Nat.mul_le_mul_left (b*x) hz)
    let d := b*x*y-a
    let e := b*x*z-a
    have hd : 0 < d := Nat.sub_pos_of_lt hl
    have h₁ : b*x*y = a+d := by unfold d; omega
    have h₂ : b*x*z = a+e := by unfold e; omega
    have hf := (factors hb hx h₁ h₂).mpr he
    have hj : a*(a+b*x*x)/d = e := Nat.div_eq_of_eq_mul_right hd hf.symm
    have hk : (a+d)/(b*x) = y := Nat.div_eq_of_eq_mul_right (by positivity) h₁.symm
    have hm : (a+e)/(b*x) = z := Nat.div_eq_of_eq_mul_right (by positivity) h₂.symm
    change (⟨x,d⟩ : (_ : ℕ) × ℕ) ∈ F
    simp only [F, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, hj, hk, hm]
    refine ⟨⟨hx, Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hb).mpr ?_)⟩,
      Nat.mem_divisors.mpr ⟨⟨e,hf.symm⟩, by positivity⟩, h₁, h₂, hy, hz, hxy, hxz⟩
    rw [show x*x*b = b*x*x by ring]
    exact (Nat.mul_le_mul_left (b*x) hy).trans hu
  have inj : Set.InjOn f T := by
    rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ h' he
    obtain ⟨hx,hy,hz,_,_,hz₁⟩ := (hT _ _ _).mp h
    obtain ⟨hu,hv,hw,_,_,hz₂⟩ := (hT _ _ _).mp h'
    have ex : x = u := congrArg Sigma.fst he
    subst u
    have ey : b*x*y-a = b*x*v-a := congrArg (fun t : (_ : ℕ) × ℕ => t.snd) he
    have l := (bounds ha hx hy hz hz₁).1
    have r := (bounds ha hu hv hw hz₂).1
    rw [← mul_assoc] at l r
    have eq := Nat.eq_of_mul_eq_mul_left (show 0 < b*x by positivity) (show b*x*y = b*x*v by omega)
    subst v
    rw [unique_last ha hx hy hz hz₁ hz₂]
  refine ⟨Set.Finite.of_injOn maps inj F.finite_toSet, ?_⟩
  change T.ncard = F.card
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun t _ => f t) maps (fun _ _ h h' e => inj h h' e) ?_
  rintro ⟨x,d⟩ h
  change (⟨x,d⟩ : (_ : ℕ) × ℕ) ∈ F at h
  simp only [F, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at h
  obtain ⟨⟨hx,_⟩,⟨hd,_⟩,h₁,h₂,hy,hz,hu,hv⟩ := h
  refine ⟨(x,_,_), (hT _ _ _).mpr ⟨hx,hy,hz,hu,hv,
    (factors hb hx h₁ h₂).mp (Nat.mul_div_cancel' hd)⟩, ?_⟩
  simp [f, h₁]

private lemma prodParity {x y : ℕ} (h : x % 2 = y % 2) : x*y % 2 = x % 2 := by
  rw [Nat.mul_mod, ← h]
  rcases Nat.mod_two_eq_zero_or_one x with e | e <;> rw [e]

private lemma scale {a b x y z : ℕ} (hb : 0 < b) (hc : a.Coprime b)
    (hx : 0 < x) (hxy : x % 2 = y % 2) (hxz : x % 2 = z % 2)
    (he : b * (x*y) * z = a * (x+y+z)) :
    (if b % 2 = 0 then 8 else if a % 2 = 0 then 2 else 1) * b ≤ x+y+z := by
  have hd : b ∣ x+y+z := hc.symm.dvd_of_dvd_mul_left ⟨x*y*z, by rw [← he]; ring⟩
  obtain ⟨k,hk⟩ := hd
  have hp : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have ht : x*y*z = a*k := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [hk] at he
    linarith only [he]
  rw [hk, mul_comm _ b]
  apply Nat.mul_le_mul_left
  split_ifs with eb ea
  · have c : Nat.Coprime 2 a := hc.symm.of_dvd_left (Nat.dvd_of_mod_eq_zero eb)
    have ex : x % 2 = 0 := by
      have : (x+y+z)%2 = 0 := by rw [hk, Nat.mul_mod, eb]; simp
      omega
    have hd8 : 8 ∣ a*k := by
      rw [← ht]
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero ex)
        (Nat.dvd_of_mod_eq_zero (hxy.symm.trans ex))) (Nat.dvd_of_mod_eq_zero (hxz.symm.trans ex))
    exact Nat.le_of_dvd hp ((c.pow_left 3).dvd_of_dvd_mul_left hd8)
  · have ex : x % 2 = 0 := by
      have : (x*y*z)%2 = 0 := by rw [ht, Nat.mul_mod, ea]; simp
      rw [prodParity ((prodParity hxy).trans hxz), prodParity hxy] at this
      exact this
    have e : b*k % 2 = 0 := by rw [← hk]; omega
    rw [Nat.mul_mod, show b % 2 = 1 by omega, one_mul, Nat.mod_mod] at e
    omega
  · exact hp

/-- Away from the first possible product K and the pair (1,K+1), use
S (p-K) < p (x+y) for S = x+y+z. For x ≥ 2 one has 2(x+y) ≤ p+4. -/
private lemma perimeter {K p x y S : ℕ} (hK : 0 < K) (hx : 0 < x) (hy : x ≤ y)
    (hp : p = x*y) (hkp : K < p) (hu : p ≤ 3*K) (he : p*S < p*(x+y) + K*S)
    (h : ¬(x = 1 ∧ p = K+1)) : 2*S ≤ (K+1)*(K+5) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hkp)
  have hm : 2*p*(x+y) + K*((K+1)*(K+5)) ≤ p*((K+1)*(K+5)) := by
    by_cases e : x = 1
    · rw [e, one_mul] at hp
      have h4 : K+2 ≤ p := by omega
      subst y
      subst x
      by_cases low : K < 3
      · interval_cases K <;> interval_cases p <;> decide
      have h5 : 2*p ≤ K*(K+3) := by nlinarith
      have h6 := Nat.mul_le_mul_left (p-(K+2)) h5
      have h7 := Nat.mul_le_mul_left (p-K) hK
      have ht : p = (p-(K+2)) + K + 2 := by omega
      have hs : p-K = p-(K+2)+2 := by omega
      rw [hs] at h7
      rw [ht] at h6 ⊢
      rw [show p-(K+2)+K+2-(K+2) = p-(K+2) by omega] at h6
      linarith only [h6, h7]
    · have h4 : 2*(x+y) ≤ p+4 := by
        have h2 : 2 ≤ x := by omega
        have h3 := h2.trans hy
        rw [hp, ← Nat.sub_add_cancel h2, ← Nat.sub_add_cancel h3]
        nlinarith only [Nat.zero_le ((x-2)*(y-2))]
      have h5 : p ≤ K*(K+5) := by nlinarith
      have h6 := Nat.mul_le_mul_left (p-(K+1)) h5
      have ht : p = p-(K+1)+K+1 := by omega
      have h7 := Nat.mul_le_mul_left p h4
      rw [ht] at h6 h7 ⊢
      rw [show p-(K+1)+K+1-(K+1) = p-(K+1) by omega] at h6
      linarith only [h6, h7]
  rw [Nat.sub_mul, Nat.sub_mul]
  have step : p*(2*S) + K*((K+1)*(K+5)) ≤ p*((K+1)*(K+5)) + K*(2*S) := by
    linarith only [hm, he]
  omega

private lemma closeProduct {a b x y z K : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hk : K = a/b+1)
    (far : (K+1)*(K+5) < 2*(if b%2=0 then 8 else if a%2=0 then 2 else 1)*b)
    (hx : 0 < x) (hy : x ≤ y) (hz : y ≤ z) (hxy : x%2 = y%2) (hxz : x%2 = z%2)
    (he : b * (x*y) * z = a * (x+y+z)) :
    x*y = K ∨ (x = 1 ∧ x*y = K+1) := by
  have hK : 0 < K := by rw [hk]; exact Nat.succ_pos _
  have hr : a < b*K := by rw [hk]; exact Nat.lt_mul_div_succ a hb
  obtain ⟨l,u⟩ := bounds ha hx hy hz he
  have hkp : K ≤ x*y := by
    rw [hk]
    exact (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm] at l)
  by_cases h : x*y = K
  · exact Or.inl h
  right
  by_contra h'
  have hu : x*y ≤ 3*K := Nat.le_of_mul_le_mul_left (by linarith only [u,hr]) hb
  have hs : x*y*(x+y+z) < x*y*(x+y) + K*(x+y+z) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=b)
    have hh := Nat.mul_lt_mul_of_pos_right hr (show 0 < x+y+z by omega)
    linarith only [hh,he]
  have h0 := perimeter hK hx hy rfl (by omega : K < x*y) hu hs h'
  have h₁ := scale hb hc hx hxy hxz he
  rw [mul_assoc] at far
  omega

/-- A thin fiber has at most one triple over each x. -/
private lemma thin {a b K : ℕ} (ha : 0 < a) (T : Set (ℕ × ℕ × ℕ))
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x % 2 = y % 2 ∧
      x % 2 = z % 2 ∧ b * (x*y) * z = a * (x+y+z))
    (close : ∀ x y z, (x,y,z) ∈ T → x*y = K ∨ (x = 1 ∧ x*y = K+1)) :
    Set.InjOn Prod.fst T := by
  rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ h' (e : x = u)
  subst u
  obtain ⟨hx,hy,hz,hxy,_,he⟩ := (hT _ _ _).mp h
  obtain ⟨_,_,_,hxv,_,he'⟩ := (hT _ _ _).mp h'
  have c := close _ _ _ h
  have c' := close _ _ _ h'
  have ep := prodParity hxy
  have ep' := prodParity hxv
  have f := Nat.eq_of_mul_eq_mul_left hx (show x*y = x*v by omega)
  subst v
  rw [unique_last ha hx hy hz he he']

private lemma ceilingWitness {a b K : ℕ} (ha : 0 < a) (T : Set (ℕ × ℕ × ℕ))
    (hT : ∀ x y z, (x,y,z) ∈ T ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x % 2 = y % 2 ∧
      x % 2 = z % 2 ∧ b * (x*y) * z = a * (x+y+z))
    (close : ∀ x y z, (x,y,z) ∈ T → x*y = K ∨ (x = 1 ∧ x*y = K+1))
    (hc : 2 < T.ncard) :
    ∃ x y z, (x,y,z) ∈ T ∧ x*y = K ∧ 3 ≤ x ∧ (K%2 = 1 → 5 ≤ x) := by
  obtain ⟨⟨x,y,z⟩,ht,⟨u,v,w⟩,ht',⟨i,j,k⟩,ht'',e,f,g⟩ :=
    (Set.two_lt_ncard (Set.finite_of_ncard_pos (by omega : 0 < T.ncard))).mp hc
  have inj := thin ha T hT close
  have xu : x ≠ u := fun he => e (inj ht ht' he)
  have xi : x ≠ i := fun he => f (inj ht ht'' he)
  have ui : u ≠ i := fun he => g (inj ht' ht'' he)
  have sizes : ∀ l m n, (l,m,n) ∈ T → 0 < l ∧ (K%2 = 1 → l%2 = 1) := by
    intro l m n h
    obtain ⟨hl,_,_,h₁,_,_⟩ := (hT _ _ _).mp h
    have hp := prodParity h₁
    have hq := close _ _ _ h
    omega
  have sx := sizes _ _ _ ht
  have su := sizes _ _ _ ht'
  have si := sizes _ _ _ ht''
  obtain (⟨l,m,n,h,hl,ho⟩ : ∃ l m n, (l,m,n) ∈ T ∧ 3 ≤ l ∧ (K%2=1 → 5 ≤ l)) := by
    by_contra! h
    have a₁ := h _ _ _ ht
    have a₂ := h _ _ _ ht'
    have a₃ := h _ _ _ ht''
    omega
  have d := close _ _ _ h
  exact ⟨l,m,n,h,by omega,hl,ho⟩

/-- For each pair in the fiber, e is a common divisor of x+y and z is an
integer multiple of (x+y)/e. An odd z forces that quotient to be odd. -/
private lemma slope {a b K r e g x y z : ℕ} (hg : 0 < g) (hr : a = r*g)
    (he : b*K-a = e*g) (hc : r.Coprime e) (hl : a < b*K) (hp : x*y = K)
    (h : b * (x*y) * z = a * (x+y+z)) : ∃ k, x+y = e*k ∧ z = r*k := by
  have h₀ : 0 < e := Nat.pos_of_mul_pos_right (by rw [← he]; omega : 0 < e*g)
  have h₁ : e*z = r*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [hp] at h
    rw [show e*z*g = e*g*z by ring, ← he, Nat.sub_mul, show r*(x+y)*g = r*g*(x+y) by ring,
      ← hr, h, mul_add a (x+y)]
    omega
  obtain ⟨k,hk⟩ := hc.symm.dvd_of_dvd_mul_left (show e ∣ r*(x+y) from ⟨z,h₁.symm⟩)
  rw [hk] at h₁
  exact ⟨k,hk,Nat.eq_of_mul_eq_mul_left h₀ (by linarith only [h₁])⟩

/-- Shift the whole fiber down to m = K-e if K is odd. -/
private lemma shiftOdd {a b K X Y Z : ℕ} (ha : 0 < a) (hl : a < b*K) (hk : K%2 = 1)
    (hX : 5 ≤ X) (hY : X ≤ Y) (hp : X*Y = K) (hZ : b*(X*Y)*Z = a*(X+Y+Z)) :
    ∃ m, 1 ≤ m ∧ m < K ∧ ∀ x y z : ℕ, 0 < x → x%2 = y%2 → x%2 = z%2 →
      (x*y = K ∨ (x = 1 ∧ x*y = K+1)) → b*(x*y)*z = a*(x+y+z) →
      ∃ w : ℕ, y ≤ w ∧ x%2 = w%2 ∧ 1*(x*y)*w = m*(x+y+w) := by
  obtain ⟨g,r,e,hg,hc,hr,he⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (b*K-a) ha)
  have ep : 0 < e := Nat.pos_of_mul_pos_right (by rw [← he]; omega : 0 < e*g)
  obtain ⟨k,h₁,_⟩ := slope hg hr he hc hl hp hZ
  have kp : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, mul_zero] at h₁
    omega
  have h₂ : e ≤ X+Y := h₁.symm ▸ Nat.le_mul_of_pos_right e kp
  have h₃ : 2*e ≤ K := by nlinarith [Nat.mul_le_mul_right Y hX]
  let m := K-e
  have hm : K = m+e := by unfold m; omega
  have hme : e ≤ m := by omega
  refine ⟨m, by omega, by omega, ?_⟩
  intro x y z hx hxy hxz hprod h
  have pp := prodParity hxy
  have hp' : x*y = K := by omega
  obtain ⟨j,hj,hz⟩ := slope hg hr he hc hl hp' h
  have hj' : j%2 = 1 := by
    rw [hz, Nat.mul_mod] at hxz
    rcases Nat.mod_two_eq_zero_or_one j with hj'|hj'
    · rw [hj', mul_zero] at hxz; omega
    · exact hj'
  have hmo : m%2 = 1 := by
    have hh : (x+y)%2 = 0 := by omega
    rw [hj, Nat.mul_mod, hj', mul_one, Nat.mod_mod] at hh
    omega
  refine ⟨m*j, by have := Nat.mul_le_mul_right j hme; omega, ?_, ?_⟩
  · rw [Nat.mul_mod, hmo, hj']; omega
  · rw [hp', hm, hj]; ring

/-- If K is even then 4 divides K. Shift to K-1, including the possible
extra pair (1,K+1), which becomes an odd triple. -/
private lemma shiftEven {K X Y : ℕ} (hk : K%2 = 0) (hX : 3 ≤ X) (hY : X ≤ Y)
    (hp : X*Y = K) (hxy : X%2 = Y%2) :
    ∃ m, 1 ≤ m ∧ m < K ∧ ∀ x y : ℕ, x%2 = y%2 →
      (x*y = K ∨ (x = 1 ∧ x*y = K+1)) →
      ∃ w : ℕ, y ≤ w ∧ x%2 = w%2 ∧ 1*(x*y)*w = m*(x+y+w) := by
  have pp := prodParity hxy
  obtain ⟨i,hi⟩ := Nat.dvd_of_mod_eq_zero (show X%2 = 0 by omega)
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero (show Y%2 = 0 by omega)
  have h4 : K = 4*(i*j) := by rw [← hp,hi,hj]; ring
  have h₁ : 9 ≤ K := by nlinarith [Nat.mul_le_mul hX (hX.trans hY)]
  let m := K-1
  have hm : K = m+1 := by unfold m; omega
  have hm' : m%2 = 1 := by omega
  have hm3 : 3 ≤ m := by omega
  refine ⟨m, by omega, by omega, ?_⟩
  rintro x y hxy' (h|⟨rfl,h⟩)
  · have hpx := prodParity hxy'
    refine ⟨m*(x+y), by have := Nat.le_mul_of_pos_left (x+y) (by omega : 0 < m); omega, ?_, ?_⟩
    · rw [Nat.mul_mod, hm', one_mul, Nat.mod_mod]; omega
    · rw [h, hm]; ring
  · rw [one_mul] at h
    let j' := 2*(i*j)+1
    have ej : 1+y = 2*j' := by unfold j'; omega
    have ej' : j'%2 = 1 := by unfold j'; omega
    refine ⟨m*j', by have := Nat.mul_le_mul_right j' hm3; omega, ?_, ?_⟩
    · rw [Nat.mul_mod, hm', ej']
    · rw [one_mul, one_mul, ej, h, hm]; ring

private lemma compress {a b K : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hk : K = a/b+1) (far : (K+1)*(K+5) < 2*(if b%2=0 then 8 else if a%2=0 then 2 else 1)*b)
    (T : ℕ → ℕ → Set (ℕ × ℕ × ℕ))
    (hT : ∀ u v x y z, (x,y,z) ∈ T u v ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x % 2 = y % 2 ∧
      x % 2 = z % 2 ∧ v * (x*y) * z = u * (x+y+z))
    (fin : ∀ m : ℕ, 0 < m → (T m 1).Finite) (hc : 2 < (T a b).ncard) :
    ∃ m, 1 ≤ m ∧ m < K ∧ (T a b).ncard ≤ (T m 1).ncard := by
  have close : ∀ x y z, (x,y,z) ∈ T a b → x*y = K ∨ (x = 1 ∧ x*y = K+1) := by
    intro x y z h
    obtain ⟨hx,hy,hz,hxy,hxz,he⟩ := (hT _ _ _ _ _).mp h
    exact closeProduct ha hb hab hk far hx hy hz hxy hxz he
  obtain ⟨X,Y,Z,h,hp,hX,hX'⟩ := ceilingWitness ha _ (hT a b) close hc
  obtain ⟨_,hY,_,hxy,_,hZ⟩ := (hT _ _ _ _ _).mp h
  have hl : a < b*K := by rw [hk]; exact Nat.lt_mul_div_succ a hb
  have existsM : ∃ m, 1 ≤ m ∧ m < K ∧ ∀ t ∈ T a b, ∃ w, (t.1,t.2.1,w) ∈ T m 1 := by
    rcases Nat.mod_two_eq_zero_or_one K with e|e
    · obtain ⟨m,hm,hm',hs⟩ := shiftEven e hX hY hp hxy
      refine ⟨m,hm,hm',?_⟩
      rintro ⟨x,y,z⟩ ht
      obtain ⟨hx,hy,_,hxy',_,_⟩ := (hT _ _ _ _ _).mp ht
      obtain ⟨w,hw,h₁,h₂⟩ := hs x y hxy' (close _ _ _ ht)
      exact ⟨w, (hT _ _ _ _ _).mpr ⟨hx,hy,hw,hxy',h₁,h₂⟩⟩
    · obtain ⟨m,hm,hm',hs⟩ := shiftOdd ha hl e (hX' e) hY hp hZ
      refine ⟨m,hm,hm',?_⟩
      rintro ⟨x,y,z⟩ ht
      obtain ⟨hx,hy,_,hxy',hxz,he⟩ := (hT _ _ _ _ _).mp ht
      obtain ⟨w,hw,h₁,h₂⟩ := hs x y z hx hxy' hxz (close _ _ _ ht) he
      exact ⟨w, (hT _ _ _ _ _).mpr ⟨hx,hy,hw,hxy',h₁,h₂⟩⟩
  obtain ⟨m,hm,hm',hs⟩ := existsM
  let f : ℕ × ℕ × ℕ → ℕ := Prod.fst
  refine ⟨m,hm,hm',?_⟩
  rw [← (thin ha _ (hT a b) close).ncard_image]
  refine le_trans (Set.ncard_le_ncard (t := f '' T m 1) ?_ ((fin m hm).image f))
    (Set.ncard_image_le (fin m hm))
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨w,hw⟩ := hs t ht
  exact ⟨(t.1,t.2.1,w),hw,rfl⟩

private lemma three {q : ℚ} (hr : IsRecord q)
    (hs : 2 ≤ Set.ncard {q' : ℚ | IsRecord q' ∧ q' < q}) : 2 < cnt q := by
  have hs' : 1 < Set.ncard {q' : ℚ | IsRecord q' ∧ q' < q} := hs
  obtain ⟨u,⟨hu,h₁⟩,v,⟨hv,h₂⟩,e⟩ := (Set.one_lt_ncard
    (Set.finite_of_ncard_pos (lt_trans Nat.one_pos hs'))).mp hs'
  rcases lt_or_gt_of_ne e with h|h
  · exact lt_of_le_of_lt (show 2 ≤ cnt v from lt_of_le_of_lt hu.1 (hv.2 u h)) (hr.2 v h₂)
  · exact lt_of_le_of_lt (show 2 ≤ cnt u from lt_of_le_of_lt hv.1 (hu.2 v h)) (hr.2 u h₁)

private lemma record_pos {q : ℚ} (hr : IsRecord q) : 0 < q := by
  have hh := hr.1
  unfold cnt at hh
  obtain ⟨⟨i,j,k⟩,ht,h⟩ := (Set.ncard_pos (Set.finite_of_ncard_pos hh)).mp hh
  unfold IsTri at ht
  dsimp only at ht
  have m : 0 < i+j+k := by omega
  have a : (2 : ℚ)*i < ((i+j+k : ℕ) : ℚ) := by exact_mod_cast (by omega : 2*i < i+j+k)
  have b : (2 : ℚ)*j < ((i+j+k : ℕ) : ℚ) := by exact_mod_cast (by omega : 2*j < i+j+k)
  have c : (2 : ℚ)*k < ((i+j+k : ℕ) : ℚ) := by exact_mod_cast (by omega : 2*k < i+j+k)
  rw [← h]
  unfold r2
  dsimp only
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr b)) (sub_pos.mpr c)) (by positivity)

/-- If a or b is even, only even tangency triples occur. The resulting denominator
bound is stronger by a factor of eight when b itself is even. -/
def H1 : Prop :=
  let D := fun a b : ℕ => ((Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
    (a * (a + b * x * x)).divisors.filter fun d =>
      let e := a * (a + b * x * x) / d
      let y := (a + d) / (b * x)
      let z := (a + e) / (b * x)
      b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
        x % 2 = y % 2 ∧ x % 2 = z % 2).card
  ∀ a b : ℕ, 0 < a → 1 < b → a.Coprime b → (a % 2 = 0 ∨ b % 2 = 0) →
    (if b % 2 = 0 then 16 else 4) * b ≤ (a / b + 2) * (a / b + 6) →
    3 ≤ D a b → ∃ m : ℕ, 1 ≤ m ∧ m ≤ a / b ∧ D a b ≤ D m 1

/-- Odd numerator and denominator. For each fixed integer part the divisor
comparisons in both statements are finite. -/
def H2 : Prop :=
  let D := fun a b : ℕ => ((Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
    (a * (a + b * x * x)).divisors.filter fun d =>
      let e := a * (a + b * x * x) / d
      let y := (a + d) / (b * x)
      let z := (a + e) / (b * x)
      b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
        x % 2 = y % 2 ∧ x % 2 = z % 2).card
  ∀ a b : ℕ, 0 < a → 1 < b → a.Coprime b → a % 2 = 1 → b % 2 = 1 →
    2 * b ≤ (a / b + 2) * (a / b + 6) →
    3 ≤ D a b → ∃ m : ℕ, 1 ≤ m ∧ m ≤ a / b ∧ D a b ≤ D m 1
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331042.main := by
  intro evenCase oddCase q hr hs
  let a := (4*q).num.natAbs
  let b := (4*q).den
  have hp : 0 < (4*q).num := Rat.num_pos.mpr (mul_pos (by norm_num) (record_pos hr))
  have ha : 0 < a := Int.natAbs_pos.mpr hp.ne'
  have hb : 0 < b := Rat.den_pos _
  have hc : a.Coprime b := Rat.reduced _
  have eq : (a : ℚ) / b = 4*q := by
    unfold a b
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp.le, Rat.num_div_den]
  by_cases be : b = 1
  · refine ⟨a,?_⟩
    rw [be, Nat.cast_one, div_one] at eq
    simpa using eq.symm
  have hb' : 1 < b := by omega
  have hlt : b*(a/b) < a := by
    refine lt_of_le_of_ne (Nat.mul_div_le a b) ?_
    intro e
    exact be (hc.symm.eq_one_of_dvd ⟨a/b,e.symm⟩)
  have eq' : (a : ℚ)/(4*b) = q := by
    apply (div_eq_iff (by positivity)).mpr
    linarith only [(div_eq_iff (by positivity)).mp eq]
  let T : ℕ → ℕ → Set (ℕ × ℕ × ℕ) := fun u v => {t |
    0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 % 2 = t.2.1 % 2 ∧
    t.1 % 2 = t.2.2 % 2 ∧ v * (t.1*t.2.1) * t.2.2 = u * (t.1+t.2.1+t.2.2)}
  have hT : ∀ u v x y z, (x,y,z) ∈ T u v ↔ 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x % 2 = y % 2 ∧
      x % 2 = z % 2 ∧ v * (x*y) * z = u * (x+y+z) := fun _ _ _ _ _ => Iff.rfl
  let D := fun a b : ℕ => ((Finset.Icc 1 (Nat.sqrt (3 * a / b))).sigma fun x =>
    (a * (a + b * x * x)).divisors.filter fun d =>
      let e := a * (a + b * x * x) / d
      let y := (a + d) / (b * x)
      let z := (a + e) / (b * x)
      b * x * y = a + d ∧ b * x * z = a + e ∧ x ≤ y ∧ y ≤ z ∧
        x % 2 = y % 2 ∧ x % 2 = z % 2).card
  have deq : ∀ u v, 0 < u → 0 < v → (T u v).Finite ∧ (T u v).ncard = D u v :=
    fun u v hu hv => divisor_count hu hv _ (hT u v)
  have t := triangle_count hb _ (hT a b)
  rw [eq'] at t
  have ht : 2 < (T a b).ncard := t.symm ▸ three hr hs
  have hd : 3 ≤ D a b := (deq a b ha hb).2 ▸ ht
  let K := a/b+1
  have hm : ∃ m : ℕ, 1 ≤ m ∧ m < K ∧ (T a b).ncard ≤ (T m 1).ncard := by
    by_cases far : (K+1)*(K+5) < 2*(if b%2=0 then 8 else if a%2=0 then 2 else 1)*b
    · exact compress ha hb hc rfl far T hT (fun m h => (deq m 1 h Nat.one_pos).1) ht
    have bound := le_of_not_gt far
    have h : ∃ m : ℕ, 1 ≤ m ∧ m ≤ a/b ∧ D a b ≤ D m 1 := by
      by_cases e : a%2 = 0 ∨ b%2 = 0
      · refine evenCase a b ha hb' hc e ?_ hd
        by_cases eb : b%2=0
        · simpa [K,eb] using bound
        · simpa [K,eb,e.resolve_right eb] using bound
      · push Not at e
        exact oddCase a b ha hb' hc (by omega) (by omega) (by simpa [K,e.1,e.2] using bound) hd
    obtain ⟨m,h₁,h₂,h₃⟩ := h
    refine ⟨m,h₁,Nat.lt_succ_of_le h₂,?_⟩
    rwa [(deq a b ha hb).2, (deq m 1 h₁ Nat.one_pos).2]
  obtain ⟨m,_,h₁,h₂⟩ := hm
  have h₃ : b*m < a := lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_of_lt_succ h₁)) hlt
  have h₄ : (m : ℚ)/(4*(1:ℕ)) < q := by
    have hcast : (b : ℚ)*m < a := by exact_mod_cast h₃
    have hq : (m : ℚ) < (a : ℚ)/b := (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    rw [eq] at hq
    norm_num
    linarith only [hq]
  rw [t, triangle_count Nat.one_pos _ (hT m 1)] at h₂
  exact False.elim (not_lt_of_ge h₂ (hr.2 _ h₄))

end OMA.R_oeis_a331042_R1
