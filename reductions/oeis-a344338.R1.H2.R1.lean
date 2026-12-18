import OMAReductions.R_oeis_a344338_R1

/-! Disjoint interval test for OEIS A344338. -/
namespace OMA.R_oeis_a344338_R1_H2_R1
open Finset OMA.S_oeis_a344338

lemma split (a l m n : ℕ) : (∑ z ∈ range (l+m), (a+z)^n) = (∑ z ∈ range l, (a+z)^n) + (∑ z ∈ range m, ((a+l)+z)^n) := by
  simp only [sum_range_add, Nat.add_assoc]

lemma pos {a l : ℕ} (ha : 0 < a) (hl : 0 < l) (n : ℕ) : 0 < (∑ z ∈ range l, (a+z)^n) := by
  exact sum_pos (fun i _ => by exact pow_pos (by omega : 0 < a+i) n) (nonempty_range_iff.mpr (by omega))

lemma mono {a l m : ℕ} (ha : 0 < a) (h : l < m) (n : ℕ) : (∑ z ∈ range l, (a+z)^n) < (∑ z ∈ range m, (a+z)^n) := by
  rw [← Nat.add_sub_of_le h.le, split]
  exact Nat.lt_add_of_pos_right (pos (by omega) (by omega) n)

lemma rise (x n : ℕ) : x^(n+1) + (n+1)*x^n ≤ (x+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (x+1) ih
    rw [pow_succ (x+1) (n+1)]
    refine le_trans ?_ h
    simp only [pow_succ]
    nlinarith [Nat.zero_le ((n+1)*x^n)]

lemma prefix_bound (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (n+1)*(∑ z ∈ range d, (0+z)^n) < d^(n+1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 0
    · simp [h, zero_pow hn.ne']
    have step := rise d n
    rw [sum_range_succ, Nat.zero_add, Nat.mul_add]
    exact lt_of_lt_of_le (Nat.add_lt_add_right (ih (by omega)) _) step

lemma cutoff {a u c v n : ℕ} (hn : 0 < n) (ha : 0 < a) (sep : a+u ≤ c)
    (eq : (∑ z ∈ range v, (c+z)^n) ≤ (∑ z ∈ range u, (a+z)^n)) : (n+1)*v < c := by
  have lower : v*c^n ≤ (∑ z ∈ range v, (c+z)^n) := by
    calc
      _ = ∑ _i ∈ range v, c^n := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.pow_le_pow_left (by omega : c ≤ c+i) n
  have upper : (∑ z ∈ range u, (a+z)^n) ≤ (∑ z ∈ range (a+u), (0+z)^n) := by rw [split, zero_add]; omega
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left (n+1) (lower.trans (eq.trans upper)))
    (prefix_bound n (a+u) hn (by omega))
  have g := lt_of_lt_of_le h (Nat.pow_le_pow_left sep (n+1))
  rw [← Nat.mul_assoc, pow_succ, Nat.mul_comm (c^n)] at g
  exact lt_of_not_ge fun bad => (not_le_of_gt g) (Nat.mul_le_mul_right _ bad)

/-- Once the right interval catches up, it leads at every higher exponent. -/
lemma crosses {a u c v n m : ℕ} (ha : 0 < a) (hu : 0 < u) (sep : a+u ≤ c)
    (eq : (∑ z ∈ range u, (a+z)^n) ≤ (∑ z ∈ range v, (c+z)^n)) (hlt : n < m) : (∑ z ∈ range u, (a+z)^m) < (∑ z ∈ range v, (c+z)^m) := by
  have step (k : ℕ) (hk : (∑ z ∈ range u, (a+z)^k) ≤ (∑ z ∈ range v, (c+z)^k)) : (∑ z ∈ range u, (a+z)^(k+1)) < (∑ z ∈ range v, (c+z)^(k+1)) := by
    calc
      _ < (∑ z ∈ range u, (a+z)^k) * c := by
        rw [sum_mul]
        apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hu.ne')
        intro i hi
        rw [pow_succ]
        simp only [mem_range] at hi
        exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
      _ ≤ (∑ z ∈ range v, (c+z)^k) * c := Nat.mul_le_mul_right c hk
      _ ≤ _ := by
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        rw [pow_succ]
        exact Nat.mul_le_mul_left _ (by omega)
  induction m, hlt using Nat.le_induction with
  | base => exact step n eq
  | succ k _ ih => exact step k ih.le

/-- Cancel the intersection, preserving the difference of the lengths. -/
lemma cancel {a b l r n : ℕ} (ha : 0 < a) (hab : a < b) (hl : 2 ≤ l)
    (hr : 2 ≤ r) (eq : (∑ z ∈ range l, (a+z)^n) = (∑ z ∈ range r, (b+z)^n)) :
    ∃ u c v : ℕ, 0 < u ∧ 0 < v ∧ a+u ≤ c ∧ 2 ≤ c+v-(a+u) ∧
      l+v = r+u ∧ (∑ z ∈ range v, (c+z)^n) ≤ (∑ z ∈ range r, (b+z)^n) ∧ (∑ z ∈ range u, (a+z)^n) = (∑ z ∈ range v, (c+z)^n) := by
  by_cases dis : a+l ≤ b
  · exact ⟨l,b,r,by omega,by omega,dis,by omega,by omega,le_rfl,eq⟩
  let t := a+l-b
  have sp : (∑ z ∈ range l, (a+z)^n) = (∑ z ∈ range (b-a), (a+z)^n) + (∑ z ∈ range t, (b+z)^n) := by
    have e : l = b-a+t := by unfold t; omega
    rw [e, split, Nat.add_sub_of_le hab.le]
  have lt : t < r := by
    have pp := pos ha (show 0 < b-a by omega) n
    by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [h] at eq; omega
    have := mono (show 0 < b by omega) h n
    omega
  have sp' := split b t (r-t) n
  rw [Nat.add_sub_of_le lt.le] at sp'
  refine ⟨b-a,b+t,r-t,by omega,by omega,by omega,by omega,?_,by omega,by omega⟩
  unfold t
  omega

/-- For any fixed shape there is a first exponent at least four
where the upper block catches up. -/
theorem first {a u c v : ℕ} (ha : 0 < a) (hv : 0 < v) (sep : a+u ≤ c) :
    ∃ k : ℕ, IsLeast {n : ℕ | 4 ≤ n ∧ (∑ z ∈ range u, (a+z)^n) ≤ (∑ z ∈ range v, (c+z)^n)} k ∧ k ≤ max 4 (c/v) := by
  let t := max 4 (c/v)
  have suff : (∑ z ∈ range u, (a+z)^t) ≤ (∑ z ∈ range v, (c+z)^t) := by
    by_contra! h
    have low : 4 ≤ t := le_max_left _ _
    have hi := cutoff (by omega : 0 < t) ha sep h.le
    have bad : t+1 ≤ c/v := (Nat.le_div_iff_mul_le hv).2 hi.le
    have : c/v ≤ t := le_max_right _ _
    omega
  let P := fun n => 4 ≤ n ∧ (∑ z ∈ range u, (a+z)^n) ≤ (∑ z ∈ range v, (c+z)^n)
  have ex : ∃ n, P n := ⟨t, le_max_left _ _, suff⟩
  exact ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩,
    Nat.find_min' ex (show P t from ⟨le_max_left _ _, suff⟩)⟩

/-- A geometric-series bound from the ratio of neighboring powers.
In particular a collision requires (v+1)*(b-1)^n > v*b^n, b = a+u. -/
theorem geometric {a u c v n : ℕ} (ha : 0 < a) (hu : 0 < u) (sep : a+u ≤ c)
    (eq : (∑ z ∈ range v, (c+z)^n) ≤ (∑ z ∈ range u, (a+z)^n)) :
    let b := a+u
    v*b^n < (v+1)*(b-1)^n := by
  intro b
  have hb : 1 < b := by unfold b; omega
  have low : v*b^n ≤ (∑ z ∈ range u, (a+z)^n) := by
    refine le_trans ?_ eq
    calc
      _ = ∑ _i ∈ range v, b^n := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.pow_le_pow_left (by unfold b; omega : b ≤ c+i) n
  have slide : (∑ z ∈ range u, (a+z)^n) * b^n ≤ (∑ z ∈ range u, ((a+1)+z)^n) * (b-1)^n := by
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro i hi
    rw [← mul_pow, ← mul_pow]
    apply Nat.pow_le_pow_left
    have h : a+i+1 ≤ b := by unfold b; simp only [mem_range] at hi; omega
    rw [Nat.mul_sub, mul_one]
    exact Nat.le_sub_of_add_le (by nlinarith)
  have change := split a 1 u n
  rw [Nat.add_comm 1 u, split a u 1] at change
  simp only [sum_range_one, Nat.add_zero] at change
  have hs : (∑ z ∈ range u, ((a+1)+z)^n) < (∑ z ∈ range u, (a+z)^n) + b^n := by
    change (∑ z ∈ range u, (a+z)^n) + b^n = a^n + (∑ z ∈ range u, ((a+1)+z)^n) at change
    rw [change]
    exact Nat.lt_add_of_pos_left (pow_pos ha _)
  have h := lt_of_le_of_lt slide (Nat.mul_lt_mul_of_pos_right hs (pow_pos (by omega) n))
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le low
  rw [hd] at h
  have gap := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (show b-1 ≤ b by omega) n)
  have gt : v*b^n*b^n < (v*b^n+b^n)*(b-1)^n := by
    simp only [Nat.add_mul] at h ⊢
    omega
  rw [← Nat.succ_mul, Nat.mul_right_comm (v+1) (b^n)] at gt
  exact lt_of_not_ge fun bad => (not_le_of_gt gt) (Nat.mul_le_mul_right _ bad)

/-- If the consecutive-power ratio reaches two at d, it does so at
every smaller positive base and at every higher exponent. -/
lemma ratio {b d k n : ℕ} (hb : 0 < b) (hbd : b ≤ d) (hkn : k ≤ n)
    (h : 2*(d-1)^k ≤ d^k) : 2*(b-1)^n ≤ b^n := by
  have hd : 0 < d := by omega
  have high : 2*(d-1)^n ≤ d^n := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [pow_add, pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) r)
  apply le_of_not_gt
  intro bad
  have h1 := Nat.mul_lt_mul_of_pos_right bad (pow_pos hd n)
  have h2 : (b-1)*d ≤ b*(d-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    omega
  have h3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 n)
  rw [mul_pow,mul_pow] at h3
  have h4 := Nat.mul_le_mul_left (b^n) high
  nlinarith only [h1,h3,h4]

theorem lower {a b l r n d k : ℕ} (ha : 0 < a) (ab : a < b) (hl : 2 ≤ l)
    (hr : 2 ≤ r) (eq : (∑ z ∈ range l, (a+z)^n) = (∑ z ∈ range r, (b+z)^n)) (hkn : k ≤ n)
    (h : 2*(d-1)^k ≤ d^k) : (d+1)^n ≤ (∑ z ∈ range r, (b+z)^n) := by
  obtain ⟨u,c,v,hu,hv,sep,_,_,hsub,e⟩ := cancel ha ab hl hr eq
  have g : v*(a+u)^n < (v+1)*(a+u-1)^n := geometric ha hu sep e.ge
  have dc : d < c := by
    by_contra! hcd
    have q := ratio (show 0 < a+u by omega) (sep.trans hcd) hkn h
    have z := Nat.mul_le_mul_left v q
    have h' := Nat.mul_le_mul_right ((a+u-1)^n) (show v+1 ≤ v*2 by omega)
    rw [← Nat.mul_assoc] at z
    omega
  apply le_trans _ hsub
  calc
    _ ≤ c^n := Nat.pow_le_pow_left dc n
    _ = (∑ z ∈ range 1, (c+z)^n) := by simp
    _ ≤ _ := by
      rcases (show 1 ≤ v from hv).eq_or_lt with h|h
      · subst v; exact le_rfl
      · exact (mono (by omega) h n).le

private lemma eighteen {a b l r : ℕ} (ha : 0 < a) (ab : a < b) (hl : 2 ≤ l)
    (hr : 2 ≤ r) (eq : (∑ z ∈ range l, (a+z)^18) = (∑ z ∈ range r, (b+z)^18)) (small : (∑ z ∈ range r, (b+z)^18) ≤ 10^27) : False := by
  obtain ⟨u,c,v,_,hv,sep,gap,_,hsub,e⟩ := cancel ha ab hl hr eq
  have hc : c^18 ≤ (∑ z ∈ range v, (c+z)^18) := by
    calc
      _ = (∑ z ∈ range 1, (c+z)^18) := by simp
      _ ≤ _ := by
        rcases (show 1 ≤ v from hv).eq_or_lt with h|h
        · subst v; exact le_rfl
        · exact (mono (by omega) h 18).le
  have bound : c < 32 := by
    by_contra! h
    exact (by decide : ¬ (32:ℕ)^18 ≤ 10^27)
      ((Nat.pow_le_pow_left h 18).trans (hc.trans (hsub.trans small)))
  have lim := cutoff (by decide : 0 < 18) ha sep e.ge
  have one : v = 1 := by omega
  have step : a+u ≤ c-1 := by omega
  have prev : (∑ z ∈ range u, (a+z)^18) ≤ (∑ z ∈ range (a+u), (0+z)^18) := by rw [split, zero_add]; omega
  have bad := lt_of_le_of_lt (Nat.mul_le_mul_left 19 (hc.trans (e.ge.trans prev)))
    (prefix_bound 18 (a+u) (by decide) (by omega))
  have table : ∀ i : Fin 32, (i.val-1)^19 ≤ 19*i.val^18 := by decide +kernel
  exact (not_le_of_gt bad) ((Nat.pow_le_pow_left step 19).trans (table ⟨c,bound⟩))

/-- All exponents at least 18 below the computational ceiling, independently
of enumeration of representations. -/
theorem tail (n N a l b r : ℕ) (hn : 18 ≤ n) (small : N ≤ 10^27)
    (h : IsRep n N a l) (h' : IsRep n N b r) : l = r := by
  obtain ⟨ha,hl,h⟩ := h
  obtain ⟨hb,hr,h'⟩ := h'
  change N = (∑ z ∈ range l, (a+z)^n) at h
  change N = (∑ z ∈ range r, (b+z)^n) at h'
  have eq := h.symm.trans h'
  have rule (x y i j : ℕ) (hx : 0 < x) (xy : x < y) (hi : 2 ≤ i)
      (hj : 2 ≤ j) (e : (∑ z ∈ range i, (x+z)^n) = (∑ z ∈ range j, (y+z)^n)) (hs : (∑ z ∈ range j, (y+z)^n) ≤ 10^27) : False := by
    rcases hn.eq_or_lt with hn|hn
    · subst n; exact eighteen hx xy hi hj e hs
    have base : 2*((27:ℕ)-1)^19 ≤ 27^19 := by decide
    have big : 10^27 < (27+1:ℕ)^n :=
      lt_of_lt_of_le (by decide : 10^27 < (27+1:ℕ)^19)
        (Nat.pow_le_pow_right (by decide) (show 19 ≤ n from hn))
    exact (not_le_of_gt big) ((lower hx xy hi hj e hn base).trans hs)
  rcases lt_trichotomy a b with ab|ab|ab
  · exact (rule a b l r ha ab hl hr eq (by omega)).elim
  · subst b
    exact le_antisymm (le_of_not_gt fun h => (mono ha h n).ne eq.symm)
      (le_of_not_gt fun h => (mono ha h n).ne eq)
  · exact (rule b a r l hb ab hr hl eq.symm (by omega)).elim

def H1 : Prop :=
  ∀ a u c v k : ℕ, 0 < a → 0 < v → v < u → a+u ≤ c → 2 ≤ c+v-(a+u) →
    IsLeast {n : ℕ | 4 ≤ n ∧ (∑ z ∈ range u, (a+z)^n) ≤ (∑ z ∈ range v, (c+z)^n)} k →
    (k+1)*v < c → (a+u-1)^k * (v+1) > v*(a+u)^k →
    k < 18 → (∑ z ∈ range (c-a), (a+z)^k) ≤ 10^27 → (∑ z ∈ range u, (a+z)^k) < (∑ z ∈ range v, (c+z)^k)

def H2 : Prop :=
  ∀ a u c v k : ℕ, 0 < a → 0 < v → v < u → a+u ≤ c → 2 ≤ c+v-(a+u) →
    IsLeast {n : ℕ | 4 ≤ n ∧ (∑ z ∈ range u, (a+z)^n) ≤ (∑ z ∈ range v, (c+z)^n)} k →
    (k+1)*v < c → (a+u-1)^k * (v+1) > v*(a+u)^k →
    10^27 < (∑ z ∈ range (c-a), (a+z)^k) → (∑ z ∈ range u, (a+z)^k) < (∑ z ∈ range v, (c+z)^k)

theorem main : H1 → H2 → OMA.R_oeis_a344338_R1.H2 := by
  intro small large n N a l b r hn left right ne
  obtain ⟨ha,hl,h⟩ := left
  obtain ⟨hb,hr,h'⟩ := right
  have rule (x i y j : ℕ) (hx : 0 < x) (hi : 2 ≤ i) (hj : 2 ≤ j) (xy : x < y)
      (ex : N = (∑ z ∈ range i, (x+z)^n)) (ey : N = (∑ z ∈ range j, (y+z)^n)) : False := by
    obtain ⟨u,c,v,hu,hv,sep,gap,_,_,e⟩ := cancel hx xy hi hj (ex.symm.trans ey)
    have vu : v < u := by
      by_contra! hle
      have zero : (∑ z ∈ range u, (x+z)^0) ≤ (∑ z ∈ range v, (c+z)^0) := by simpa using hle
      exact (crosses hx hu sep zero (show 0 < n by omega)).ne e
    obtain ⟨k,hk,_⟩ := first (u := u) hx hv sep
    have le := hk.2 (show n ∈ {j : ℕ | 4 ≤ j ∧ (∑ z ∈ range u, (x+z)^j) ≤ (∑ z ∈ range v, (c+z)^j)} from ⟨hn,e.le⟩)
    rcases le.eq_or_lt with same|lt
    · subst k
      have cut := cutoff (by omega : 0 < n) hx sep e.ge
      have ratio := geometric hx hu sep e.ge
      dsimp only at ratio
      rw [mul_comm (v+1)] at ratio
      by_cases huge : 10^27 < (∑ z ∈ range (c-x), (x+z)^n)
      · exact (large x u c v n hx hv vu sep gap hk cut ratio huge).ne e
      have high : n < 18 := by
        by_contra! h18
        let t := c-(x+u)
        have hc : x+u+t = c := by unfold t; omega
        have pad : (∑ z ∈ range (u+t), (x+z)^n) = (∑ z ∈ range (t+v), ((x+u)+z)^n) := by
          rw [split,split (x+u),hc,e,Nat.add_comm]
        exact (show u+t ≠ t+v by omega) (tail n _ x (u+t) (x+u) (t+v) h18
          (show (∑ z ∈ range (u+t), (x+z)^n) ≤ 10^27 by rw [show u+t = c-x by omega]; exact le_of_not_gt huge) ⟨hx,by omega,rfl⟩ ⟨by omega,by omega,pad⟩)
      exact (small x u c v n hx hv vu sep gap hk cut ratio high (le_of_not_gt huge)).ne e
    · exact (crosses hx hu sep hk.1.2 lt).ne e
  rcases lt_trichotomy a b with ab|ab|ab
  · exact rule a l b r ha hl hr ab h h'
  · subst b
    have eq : (∑ z ∈ range l, (a+z)^n) = (∑ z ∈ range r, (a+z)^n) := h.symm.trans h'
    rcases lt_or_gt_of_ne ne with x|x
    · exact (mono ha x n).ne eq
    · exact (mono ha x n).ne eq.symm
  · exact rule b r a l hb hr hl ab h' h

end OMA.R_oeis_a344338_R1_H2_R1
