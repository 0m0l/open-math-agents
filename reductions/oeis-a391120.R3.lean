import OMAStatements.S_oeis_a391120

-- Credit: @Zac0dev
/-!
Split at the rightmost nonzero digit above the units. With D = 10^r
the base is b + D*a. In a power of the base the first four uncarried
coefficients are b^k, k*a*b^(k-1), choose(k,2)*a^2*b^(k-2) and
choose(k,3)*a^3*b^(k-3). Passing quotients to the left gives L, Q, C.
The recurrence z collects all terms of degree at least four after division
by D^4. Thus C/D + z is the entire part above the first four blocks.

The hypotheses only concern the higher part when every lower block
misses. They distinguish no outgoing carry from L or Q, a carry from
Q only, and a carry from L with unrestricted subsequent propagation.
A carry from the units block into L is retained throughout.
-/

namespace OMA.R_oeis_a391120_R3

/-- No carry from either L or Q. -/
def H1 : Prop :=
  ∀ a b r : ℕ, 0 < a → a%10 ≠ 0 → 1 ≤ b → b ≤ 2 → 0 < r →
    let D := 10^r
    let L := fun k : ℕ => k*a*b^(k-1) + b^k/D
    let Q := fun k : ℕ => k.choose 2*a^2*b^(k-2)
    let C := fun k : ℕ => k.choose 3*a^3*b^(k-3)
    (∀ k ≤ 11, L k < D) →
    (∀ k ≤ 11, Q k < D) →
    (∀ k ≤ 11, ∀ j < r, b^k/10^j%10 ≠ 9 ∧ L k/10^j%10 ≠ 9 ∧
      Q k/10^j%10 ≠ 9 ∧ C k/10^j%10 ≠ 9) →
    ∀ z : ℕ → ℕ, z 0 = 0 →
      (∀ k : ℕ, z (k+1) = (b+D*a)*z k + k.choose 3*a^4*b^(k-3)) →
      ∃ k ≤ 11, 9 ∈ Nat.digits 10 (C k/D + z k)

/-- Only Q sends a carry into the next block. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 0 < a → a%10 ≠ 0 → 1 ≤ b → b ≤ 2 → 0 < r →
    let D := 10^r
    let L := fun k : ℕ => k*a*b^(k-1) + b^k/D
    let Q := fun k : ℕ => k.choose 2*a^2*b^(k-2)
    let C := fun k : ℕ => k.choose 3*a^3*b^(k-3) + Q k/D
    (∀ k ≤ 11, L k < D) →
    (∃ k ≤ 11, D ≤ Q k) →
    (∀ k ≤ 11, ∀ j < r, b^k/10^j%10 ≠ 9 ∧ L k/10^j%10 ≠ 9 ∧
      Q k/10^j%10 ≠ 9 ∧ C k/10^j%10 ≠ 9) →
    ∀ z : ℕ → ℕ, z 0 = 0 →
      (∀ k : ℕ, z (k+1) = (b+D*a)*z k + k.choose 3*a^4*b^(k-3)) →
      ∃ k ≤ 11, 9 ∈ Nat.digits 10 (C k/D + z k)

/-- Some L sends a carry, and all later carries are retained. -/
def H3 : Prop :=
  ∀ a b r : ℕ, 0 < a → a%10 ≠ 0 → 1 ≤ b → b ≤ 9 → 0 < r →
    let D := 10^r
    (3 ≤ b → r ≤ 4) →
    let L := fun k : ℕ => k*a*b^(k-1) + b^k/D
    let Q := fun k : ℕ => k.choose 2*a^2*b^(k-2) + L k/D
    let C := fun k : ℕ => k.choose 3*a^3*b^(k-3) + Q k/D
    (∃ k ≤ 11, D ≤ L k) →
    (∀ k ≤ 11, ∀ j < r, b^k/10^j%10 ≠ 9 ∧ L k/10^j%10 ≠ 9 ∧
      Q k/10^j%10 ≠ 9 ∧ C k/10^j%10 ≠ 9) →
    ∀ z : ℕ → ℕ, z 0 = 0 →
      (∀ k : ℕ, z (k+1) = (b+D*a)*z k + k.choose 3*a^4*b^(k-3)) →
      ∃ k ≤ 11, 9 ∈ Nat.digits 10 (C k/D + z k)

theorem position {n d j : ℕ} (hd : d ≠ 0) (h : n / 10 ^ j % 10 = d) :
    d ∈ Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    have hn : n ≠ 0 := by rintro rfl; simp at h; omega
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    exact List.mem_cons.mpr (Or.inl (by simpa using h.symm))
  | succ j ih =>
    have hn : n ≠ 0 := by rintro rfl; simp at h; omega
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    exact List.mem_cons_of_mem _ (ih (by rw [Nat.div_div_eq_div_mul, ← pow_succ'];exact h))

private theorem strip_form (n : ℕ) (hn : 0 < n) :
    ∃ m t : ℕ, 0 < m ∧ ¬ 10 ∣ m ∧ n = m*10^t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h10 : 10 ∣ n
    · obtain ⟨q,rfl⟩ := h10
      obtain ⟨m,t,hm,hm',h⟩ := ih q (by omega) (by omega)
      exact ⟨m,t+1,hm,hm',by rw [pow_succ, h]; ring⟩
    exact ⟨n,0,hn,h10,by simp⟩

/-- Write the base as b + D*a using the largest power D of ten dividing
the part above the units digit. This makes the next nonzero digit canonical. -/
lemma splitBase {m : ℕ} (hm : 10 ≤ m) (ht : m%10 ≠ 0) :
    ∃ a b r : ℕ, 0<a ∧ a%10≠0 ∧ 1≤b ∧ b≤9 ∧ 0<r ∧ m=b+10^r*a := by
  obtain ⟨a,t,ha,ha',he⟩ := strip_form (m/10) (by omega)
  refine ⟨a,m%10,t+1,ha,by omega,by omega,by omega,by omega,?_⟩
  calc
    m = m%10 + 10*(m/10) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [he,pow_succ];ring

/-- The part beginning in degree four evolves by multiplication plus
the contribution from degree three. The first four terms stay explicit. -/
lemma expand (a b D : ℕ) :
    ∃ z : ℕ → ℕ, z 0 = 0 ∧
      (∀ k : ℕ, z (k+1) = (b+D*a)*z k + k.choose 3*a^4*b^(k-3)) ∧
      ∀ k : ℕ, (b+D*a)^k =
        b^k + D*(k*a*b^(k-1) + D*(k.choose 2*a^2*b^(k-2) +
          D*(k.choose 3*a^3*b^(k-3) + D*z k))) := by
  let z : ℕ → ℕ := Nat.rec 0 (fun k y => (b+D*a)*y+k.choose 3*a^4*b^(k-3))
  refine ⟨z,rfl,fun _ => rfl,?_⟩
  have hz (k : ℕ) : z (k+1) = (b+D*a)*z k + k.choose 3*a^4*b^(k-3) := rfl
  intro k
  induction k with
  | zero => simp [z]
  | succ k ih =>
    rw [pow_succ,ih,hz]
    match k with
    | 0 | 1 | 2 => norm_num [Nat.choose]; ring
    | n+3 =>
      rw [Nat.choose_succ_succ (n+3) 2, Nat.choose_succ_succ (n+3) 1, Nat.choose_one_right]
      simp only [Nat.add_sub_cancel, show n+3+1-2=n+2 by omega, show n+3+1-3=n+1 by omega,
        show n+3-1=n+2 by omega, show n+3-2=n+1 by omega, pow_succ b]
      ring

lemma goUp {d n r : ℕ} (h : d ∈ Nat.digits 10 (n/10^r)) :
    d ∈ Nat.digits 10 n := by
  induction r generalizing n with
  | zero => simpa using h
  | succ r ih =>
    have hn : n ≠ 0 := by rintro rfl; simp at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    exact List.mem_cons_of_mem _ (ih (n:=n/10) (by rwa [Nat.div_div_eq_div_mul,←pow_succ']))

lemma localBlock {x y j r d : ℕ} (h : d ∉ Nat.digits 10 (x + 10^r*y))
    (hd : d ≠ 0) (hj : j<r) : x/10^j%10 ≠ d := by
  intro he
  have hh : x+10^r*y ≡ x [MOD 10^r] := by rw [add_comm]; exact Nat.ModEq.modulus_mul_add
  have hv : 10^j*10 ∣ (10:ℕ)^r := by rw [←pow_succ];exact pow_dvd_pow _ hj
  apply h
  apply position (j:=j) hd
  rw [← Nat.mod_mul_right_div_self, hh.of_dvd hv, Nat.mod_mul_right_div_self, he]

lemma carry {x y r d : ℕ} (h : d ∉ Nat.digits 10 (x + 10^r*y)) :
    d ∉ Nat.digits 10 (x/10^r+y) := by
  intro he
  exact h (goUp (r:=r) (by rw [Nat.add_mul_div_left _ _ (by positivity)];exact he))

/-- Four exact successive divisions, with no size assumption on a coefficient. -/
lemma readFour {x y w v z r d : ℕ} (hd : d ≠ 0)
    (h : d ∉ Nat.digits 10 (x + 10^r*(y + 10^r*(w + 10^r*(v + 10^r*z)))) ) :
    let L := y+x/10^r
    let Q := w+L/10^r
    let C := v+Q/10^r
    (∀ j<r, x/10^j%10 ≠ d ∧ L/10^j%10 ≠ d ∧ Q/10^j%10 ≠ d ∧ C/10^j%10 ≠ d) ∧
    d ∉ Nat.digits 10 (C/10^r+z) := by
  have step {p q u : ℕ} (hh : d ∉ Nat.digits 10 (p+10^r*(q+10^r*u))) :
      d ∉ Nat.digits 10 (q+p/10^r+10^r*u) := by
    rw [add_comm q,add_assoc]
    exact carry hh
  have h1 := step h
  have h2 := step h1
  have h3 := step h2
  exact ⟨fun _ hj => ⟨localBlock h hd hj,localBlock h1 hd hj,localBlock h2 hd hj,
    localBlock h3 hd hj⟩,carry h3⟩

lemma tail {b r : ℕ} (hb : 3 ≤ b) (hu : b ≤ 9)
    (hl : ∀ k ≤ 11, ∀ j < r, b^k/10^j%10 ≠ 9) : r ≤ 4 := by
  by_contra! h
  rcases (by omega : b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hl 2 (by decide) 0 (by omega) (by decide)
  · exact hl 6 (by decide) 1 (by omega) (by decide)
  · exact hl 8 (by decide) 4 (by omega) (by decide)
  · exact hl 4 (by decide) 1 (by omega) (by decide)
  · exact hl 2 (by decide) 0 (by omega) (by decide)
  · exact hl 4 (by decide) 1 (by omega) (by decide)
  · exact hl 1 (by decide) 0 (by omega) (by decide)

lemma normalized (h1 : H1) (h2 : H2) (h3 : H3) {m : ℕ}
    (hm : 10 ≤ m) (ht : m%10 ≠ 0) : ∃ k ≤ 11, 9 ∈ Nat.digits 10 (m^k) := by
  obtain ⟨a,b,r,ha,ha',hb,hb',hr,he⟩ := splitBase hm ht
  rw [he]
  by_contra! miss
  let D := 10^r
  let L := fun k : ℕ => k*a*b^(k-1) + b^k/D
  let Q := fun k : ℕ => k.choose 2*a^2*b^(k-2)
  let C := fun k : ℕ => k.choose 3*a^3*b^(k-3)
  obtain ⟨z,hz,hs,hx⟩ := expand a b D
  have rows (k : ℕ) (hk : k ≤ 11) :=
    readFour (d:=9) (r:=r) (x:=b^k) (y:=k*a*b^(k-1)) (w:=Q k) (v:=C k)
      (z:=z k) (by decide) (by have h := miss k hk; rw [hx] at h; exact h)
  have small : 3 ≤ b → r ≤ 4 :=
    fun h => tail h hb' (fun k hk j hj => ((rows k hk).1 j hj).1)
  by_cases hl : ∀ k ≤ 11, L k < D
  · have hb2 : b ≤ 2 := by
      by_contra! high
      have hu : D ≤ 10^4 := Nat.pow_le_pow_right (by decide) (small high)
      have hv := hl 11 (by decide)
      have hw := Nat.mul_le_mul (by omega : 11 ≤ 11*a) (Nat.pow_le_pow_left (show 3 ≤ b from high) 10)
      change 11*a*b^10 + b^11/D < D at hv
      have := Nat.zero_le (b^11/D)
      omega
    have eqL (k : ℕ) (hk : k ≤ 11) : L k/D=0 := Nat.div_eq_of_lt (hl k hk)
    have sec (k : ℕ) (hk : k ≤ 11) :
        (∀ j < r, b^k/10^j%10 ≠ 9 ∧ L k/10^j%10 ≠ 9 ∧ Q k/10^j%10 ≠ 9 ∧
          (C k + Q k/D)/10^j%10 ≠ 9) ∧ 9 ∉ Nat.digits 10 ((C k+Q k/D)/D+z k) := by
      have h := rows k hk
      have h0 : (k*a*b^(k-1)+b^k/10^r)/10^r=0 := eqL k hk
      dsimp only at h
      rw [h0,add_zero] at h
      exact h
    by_cases hq : ∀ k ≤ 11, Q k < D
    · have eqQ (k : ℕ) (hk : k ≤ 11) := Nat.div_eq_of_lt (hq k hk)
      obtain ⟨k,hk,hit⟩ := h1 a b r ha ha' hb hb2 hr hl hq (by
        intro k hk j hj
        have h := (sec k hk).1 j hj
        rw [eqQ k hk,add_zero] at h
        exact h) z hz hs
      have hh := (sec k hk).2
      rw [eqQ k hk,add_zero] at hh
      exact hh hit
    push Not at hq
    obtain ⟨k,hk,hit⟩ := h2 a b r ha ha' hb hb2 hr hl hq (fun k hk => (sec k hk).1) z hz hs
    exact (sec k hk).2 hit
  push Not at hl
  obtain ⟨k,hk,hit⟩ := h3 a b r ha ha' hb hb' hr small hl (fun k hk => (rows k hk).1) z hz hs
  exact (rows k hk).2 hit

open OMA.S_oeis_a391120 in
lemma strip {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : a (n*10^t) = a n := by
  classical
  have hm (k : ℕ) :
      9 ∈ Nat.digits 10 ((n*10^t)^k) ↔ 9 ∈ Nat.digits 10 (n^k) := by
    rw [mul_pow, ← pow_mul, mul_comm, Nat.digits_base_pow_mul (by decide) (by positivity)]
    simp
  unfold a
  split_ifs with h₁ h₂ h₂
  · congr 1
    exact le_antisymm (Nat.find_min' h₁ ((hm _).2 (Nat.find_spec h₂)))
      (Nat.find_min' h₂ ((hm _).1 (Nat.find_spec h₁)))
  · exact (h₂ ⟨_, (hm _).1 (Nat.find_spec h₁)⟩).elim
  · exact (h₁ ⟨_, (hm _).2 (Nat.find_spec h₂)⟩).elim
  · rfl

lemma two : OMA.S_oeis_a391120.a 2 = 12 := by
  classical
  have hh : 9 ∈ Nat.digits 10 (2^12) := position (j:=1) (by decide) (by decide)
  have hb : ∀ k < 12, 9 ∉ Nat.digits 10 (2^k) := by decide +kernel
  have h : ∃ k : ℕ, 9 ∈ Nat.digits 10 (2^k) := ⟨12,hh⟩
  unfold OMA.S_oeis_a391120.a
  rw [dif_pos h]
  have he : Nat.find h = 12 :=
    le_antisymm (Nat.find_min' h hh) (le_of_not_gt fun lt => hb _ lt (Nat.find_spec h))
  rw [he]; norm_num

lemma single {m : ℕ} (hm : 3 ≤ m) (hu : m < 10) :
    ∃ k ≤ 11, 9 ∈ Nat.digits 10 (m^k) := by
  rcases (by omega : m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,by decide,position (j:=0) (by decide) (by decide)⟩
  · exact ⟨6,by decide,position (j:=1) (by decide) (by decide)⟩
  · exact ⟨8,by decide,position (j:=4) (by decide) (by decide)⟩
  · exact ⟨4,by decide,position (j:=1) (by decide) (by decide)⟩
  · exact ⟨2,by decide,position (j:=0) (by decide) (by decide)⟩
  · exact ⟨4,by decide,position (j:=1) (by decide) (by decide)⟩
  · exact ⟨1,by decide,position (j:=0) (by decide) (by decide)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a391120.main := by
  classical
  intro h1 h2 h3 n hn
  obtain ⟨m,t,hm,h10,rfl⟩ := strip_form n hn
  rw [strip hm]
  have cancel (b : ℕ) (hb : b%10≠0) (u v : ℕ) (e : m*10^u=b*10^v) : m=b := by
    induction u generalizing v with
    | zero =>
      cases v with
      | zero => simpa using e
      | succ v =>
        rw [pow_zero,mul_one,pow_succ,←mul_assoc] at e
        exact (h10 ⟨b*10^v,by omega⟩).elim
    | succ u ih =>
      cases v with
      | zero =>
        rw [pow_zero,mul_one,pow_succ,←mul_assoc] at e
        omega
      | succ v =>
        rw [pow_succ,pow_succ,←mul_assoc,←mul_assoc] at e
        exact ih v (Nat.eq_of_mul_eq_mul_right (by decide : 0<10) e)
  have eqv (b : ℕ) (hb : b%10≠0) :
      (∃ j : ℕ, m*10^t = b*10^j) ↔ m=b :=
    ⟨fun ⟨j,e⟩ => cancel b hb t j e, fun e => ⟨t,by rw [e]⟩⟩
  have h10' := eqv 1 (by decide)
  simp only [one_mul] at h10'
  rw [h10',eqv 2 (by decide)]
  by_cases h : m=1
  · subst m
    have hnone : ¬∃ k : ℕ, 9 ∈ Nat.digits 10 (1^k) := by simp
    unfold OMA.S_oeis_a391120.a
    rw [dif_neg hnone]
    norm_num
  by_cases ht : m=2
  · rw [ht,two]; norm_num
  obtain ⟨k,hk,hit⟩ : ∃ k ≤ 11, 9 ∈ Nat.digits 10 (m^k) := by
    by_cases hu : m < 10
    · exact single (by omega) hu
    exact normalized h1 h2 h3 (m:=m) (by omega) (by omega)
  have ex : ∃ k : ℕ, 9 ∈ Nat.digits 10 (m^k) := ⟨k,hit⟩
  have := Nat.find_min' ex hit
  unfold OMA.S_oeis_a391120.a
  rw [dif_pos ex]
  omega

end OMA.R_oeis_a391120_R3
