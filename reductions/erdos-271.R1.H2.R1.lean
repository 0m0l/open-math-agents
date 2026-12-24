import OMAReductions.R_erdos_271_R1

-- Reduction erdos-271.R1.H2.R1 of step erdos-271.R1.H2
-- Credit: @Cameron-Lyons

namespace OMA.R_erdos_271_R1_H2_R1

open OMA.S_erdos_271 Finset Asymptotics Filter

/- Count distinct values 2*a j - a i for i,j below 2^r, with the diagonal
included. Natural subtraction adds no spurious zero since a 0 = 0.
All three estimates concern finite sets and natural numbers. In H3 the
alternative is allowed to depend on the scale r. -/

/-- Lower bound on the size of the image. -/
def H1 : Prop := ∀ (n : ℕ) (a : ℕ → ℕ), 2 ≤ n → IsStanleySeq n a →
  ∃ C N : ℕ, ∀ r : ℕ, N ≤ r →
    let S := ((range (2^r)) ×ˢ (range (2^r))).image (fun p => 2*a p.2 - a p.1)
    3^r ≤ C*S.card

/-- Saving a factor of r over the number of ordered pairs. -/
def H2 : Prop := ∀ (n : ℕ) (a : ℕ → ℕ), 2 ≤ n → IsStanleySeq n a →
  ∃ C N : ℕ, ∀ r : ℕ, N ≤ r →
    let S := ((range (2^r)) ×ˢ (range (2^r))).image (fun p => 2*a p.2 - a p.1)
    r*S.card ≤ C*4^r

/-- Exclude intermediate image sizes at each sufficiently large scale. -/
def H3 : Prop := ∀ (n : ℕ) (a : ℕ → ℕ), 2 ≤ n → IsStanleySeq n a →
  ∃ C N : ℕ, ∀ r : ℕ, N ≤ r →
    let S := ((range (2^r)) ×ˢ (range (2^r))).image (fun p => 2*a p.2 - a p.1)
    S.card ≤ C*3^r ∨ 4^r ≤ C*r*S.card

/-- For a skipped integer, the failed greedy insertion supplies the two
earlier terms. An integer in the sequence is covered by the diagonal. -/
lemma covered (n k x : ℕ) (a : ℕ → ℕ) (ha : IsStanleySeq n a)
    (hn : n ≤ x) (hx : x < a k) : ∃ i < k, ∃ j < k, 2*a j - a i = x := by
  obtain ⟨h0,h1,hmono,hgreedy⟩ := ha
  induction k with
  | zero => omega
  | succ k ih =>
    rcases lt_trichotomy x (a k) with lt|eq|gt
    · obtain ⟨i,hi,j,hj,e⟩ := ih lt
      exact ⟨i,by omega,j,by omega,e⟩
    · exact ⟨k,by omega,k,by omega,by omega⟩
    have hk : 1 ≤ k := by
      by_contra! h
      have : k = 0 := by omega
      subst k
      change x < a 1 at hx
      omega
    have old : ThreeAPFree (a '' Set.Iic k) := by
      apply (hgreedy k hk).1.mono
      exact Set.image_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ k))
    have below : ∀ t ∈ a '' Set.Iic k, t < x := by
      rintro _ ⟨i,hi,rfl⟩
      exact (hmono.monotone hi).trans_lt gt
    by_contra h
    have forbid : ∀ u ∈ a '' Set.Iic k, ∀ v ∈ a '' Set.Iic k, u+x ≠ v+v := by
      rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ he
      exact h ⟨i,Nat.lt_succ_of_le hi,j,Nat.lt_succ_of_le hj,by omega⟩
    apply (hgreedy k hk).2 x gt hx
    intro u hu v hv w hw he
    have bound : ∀ t ∈ insert x (a '' Set.Iic k), t ≤ x := by
      rintro t (rfl|ht)
      · exact le_rfl
      · exact (below t ht).le
    have bu := bound u hu
    have bw := bound w hw
    rcases hv with rfl|hv
    · omega
    have bv := below v hv
    rcases hu with rfl|hu
    · rcases hw with rfl|hw
      · omega
      · exact (forbid w hw v hv (by omega)).elim
    rcases hw with rfl|hw
    · exact (forbid u hu v hv he).elim
    exact old hu hv hw he

lemma count_bounds (n k : ℕ) (a : ℕ → ℕ) (ha : IsStanleySeq n a) :
    let c := ((range k ×ˢ range k).image (fun p => 2*a p.2 - a p.1)).card
    a k ≤ c+n ∧ c ≤ 2*a k := by
  let S := (range k ×ˢ range k).image (fun p => 2*a p.2 - a p.1)
  have lower : Ico n (a k) ⊆ S := by
    intro x hx
    obtain ⟨hn,hx⟩ := mem_Ico.mp hx
    obtain ⟨i,hi,j,hj,he⟩ := covered n k x a ha hn hx
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,he⟩
  have upper : S ⊆ range (2*a k) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have h := ha.2.2.1 (mem_range.mp (mem_product.mp hp).2)
    exact mem_range.mpr (by omega)
  have l := card_le_card lower
  have u := card_le_card upper
  rw [Nat.card_Ico] at l
  rw [card_range] at u
  change a k ≤ S.card+n ∧ S.card ≤ 2*a k
  omega

lemma count_mono (a : ℕ → ℕ) :
    Monotone (fun r : ℕ =>
      ((range (2^r) ×ˢ range (2^r)).image (fun p => 2*a p.2 - a p.1)).card) := by
  intro i j h
  have sub := range_mono (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  exact card_le_card (image_mono _ (product_subset_product sub sub))

/-- At large scales, a value in the large range already exceeds the
upper threshold of the small range at the next scale. -/
lemma separated (C : ℕ) :
    ∀ᶠ r : ℕ in atTop, C*r*(C*3^(r+1)) < 4^r := by
  have h := (tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3:ℝ)/4 < 1)).const_mul (3*(C:ℝ)^2)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with r hr
  change 3*(C:ℝ)^2*((r:ℝ)*(3/4)^r) < 1 at hr
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hr
  have h' : (C:ℝ)*r*(C*3^(r+1)) < (4:ℝ)^r := by
    rw [pow_succ]
    calc
      _ = 3*(C:ℝ)^2*((r:ℝ)*3^r) := by ring
      _ < _ := hr
  exact_mod_cast h'

lemma stabilize (c : ℕ → ℕ) (hc : Monotone c) (C : ℕ)
    (h : ∀ᶠ r in atTop, c r ≤ C*3^r ∨ 4^r ≤ C*r*c r) :
    (∀ᶠ r in atTop, c r ≤ C*3^r) ∨ (∀ᶠ r in atTop, 4^r ≤ C*r*c r) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (separated C))
  by_cases big : ∃ r ≥ N, 4^r ≤ C*r*c r
  · obtain ⟨r,hr,he⟩ := big
    right
    refine eventually_atTop.2 ⟨r, ?_⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact he
    | succ k hk ih =>
      rcases (hN (k+1) (by omega)).1 with small|large
      · have hle := (hc (Nat.le_succ k)).trans small
        exact ((hN k (by omega)).2.not_ge (ih.trans (Nat.mul_le_mul_left _ hle))).elim
      · exact large
  · left
    exact eventually_atTop.2 ⟨N,fun r hr => (hN r hr).1.resolve_right
      (fun he => big ⟨r,hr,he⟩)⟩

/-- Transfer estimates on counts at powers of two to estimates at all
indices. The comparison function need only be controlled within a block. -/
lemma interpolate (a c : ℕ → ℕ) (g u : ℕ → ℝ) (ha : Monotone a)
    (hc : ∀ᶠ r : ℕ in atTop, c r ≤ 2*a (2^r) ∧ a (2^r) ≤ 2*c r)
    (A B L U V : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hb : ∀ᶠ r : ℕ in atTop, u r ≤ A * (c r : ℝ) ∧ (c r : ℝ) ≤ B * u r)
    (hu : ∀ r : ℕ, 1 ≤ r → u (r+1) ≤ V * u r)
    (hg : ∀ r k : ℕ, 1 ≤ r → 2^r ≤ k → k < 2^(r+1) →
      0 ≤ g k ∧ u r ≤ L * g k ∧ g k ≤ U * u r) :
    (fun k => (a k : ℝ)) =Θ[atTop] g := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and hb)
  have bounds : ∀ᶠ k : ℕ in atTop,
      ‖(a k : ℝ)‖ ≤ (2*B*V*L) * ‖g k‖ ∧ ‖g k‖ ≤ (U*A*2) * ‖(a k : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop (2^(N+1) : ℕ)] with k hk
    let r := Nat.log 2 k
    have hr : N+1 ≤ r := Nat.le_log_of_pow_le (by decide) hk
    have hkpos : 0 < k := lt_of_lt_of_le (by positivity) hk
    have hlo : 2^r ≤ k := Nat.pow_log_le_self _ hkpos.ne'
    have hhi : k < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) k
    obtain ⟨hpos,hglo,hghi⟩ := hg r k (by omega) hlo hhi
    obtain ⟨⟨cl,_⟩,ul,_⟩ := hN r (by omega)
    obtain ⟨⟨_,ch⟩,_,uh⟩ := hN (r+1) (by omega)
    have low : (c r : ℝ) ≤ 2 * (a k : ℝ) := by
      exact_mod_cast cl.trans (Nat.mul_le_mul_left 2 (ha hlo))
    have high : (a k : ℝ) ≤ 2 * (c (r+1) : ℝ) := by
      exact_mod_cast (ha hhi.le).trans ch
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hpos]
    constructor
    · calc
        _ ≤ 2*(c (r+1) : ℝ) := high
        _ ≤ 2*(B*u (r+1)) := by gcongr
        _ ≤ 2*(B*(V*u r)) := by gcongr; exact hu r (by omega)
        _ ≤ 2*(B*(V*(L*g k))) := by gcongr
        _ = _ := by ring
    · calc
        _ ≤ U*u r := hghi
        _ ≤ U*(A*(c r : ℝ)) := by gcongr
        _ ≤ U*(A*(2*(a k : ℝ))) := by gcongr
        _ = _ := by ring
  exact ⟨isBigO_iff.mpr ⟨_,bounds.mono fun _ h => h.1⟩,
    isBigO_iff.mpr ⟨_,bounds.mono fun _ h => h.2⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a3c07b2f479042d5a9003df2d637ee7f1d436a1b/reductions/erdos-271.R2.lean#L371-L372 (via LTS Wiki)
lemma rpow_logb_three : (2 : ℝ) ^ Real.logb 2 3 = 3 := by
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a3c07b2f479042d5a9003df2d637ee7f1d436a1b/reductions/erdos-271.R2.lean#L375-L377 (via LTS Wiki)
lemma rpow_logb_pow (m : ℕ) : ((2 : ℝ) ^ m) ^ Real.logb 2 3 = (3 : ℝ) ^ m := by
  rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_logb_three, Real.rpow_natCast]

lemma power_block (r k : ℕ) (h : 2^r ≤ k) (h' : k < 2^(r+1)) :
    0 ≤ (k:ℝ) ^ Real.logb 2 3 ∧
    (3:ℝ)^r ≤ 1 * (k:ℝ) ^ Real.logb 2 3 ∧
    (k:ℝ) ^ Real.logb 2 3 ≤ 3 * (3:ℝ)^r := by
  have hp := (Real.logb_pos (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) < 3)).le
  have h₁ : (2:ℝ)^r ≤ k := by exact_mod_cast h
  have h₂ : (k:ℝ) ≤ 2^(r+1) := by exact_mod_cast h'.le
  refine ⟨by positivity, ?_, ?_⟩
  · rw [one_mul,← rpow_logb_pow]
    exact Real.rpow_le_rpow (by positivity) h₁ hp
  · calc
      _ ≤ ((2:ℝ)^(r+1)) ^ Real.logb 2 3 := Real.rpow_le_rpow (by positivity) h₂ hp
      _ = _ := by rw [rpow_logb_pow,pow_succ,mul_comm]

lemma log_block (r k : ℕ) (hr : 1 ≤ r) (h : 2^r ≤ k) (h' : k < 2^(r+1)) :
    0 ≤ (k:ℝ)^2 / Real.log k ∧
    (4:ℝ)^r / r ≤ (2*Real.log 2) * ((k:ℝ)^2 / Real.log k) ∧
    (k:ℝ)^2 / Real.log k ≤ (4/Real.log 2) * ((4:ℝ)^r / r) := by
  have h₁ : (2:ℝ)^r ≤ k := by exact_mod_cast h
  have h₂ : (k:ℝ) ≤ 2^(r+1) := by exact_mod_cast h'.le
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0:ℝ) < r := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkp : (0:ℝ) < k := lt_of_lt_of_le (by positivity) h₁
  have lo := Real.log_le_log (by positivity) h₁
  have hi := Real.log_le_log hkp h₂
  rw [Real.log_pow] at lo hi
  have logpos := lt_of_lt_of_le (mul_pos hrp hl) lo
  have logupper : Real.log k ≤ (2*Real.log 2)*r := by
    push_cast at hi
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') hl.le]
  have sq (i : ℕ) : ((2:ℝ)^i)^2 = 4^i := by
    rw [← pow_mul, mul_comm i, pow_mul]; norm_num
  have slo : (4:ℝ)^r ≤ (k:ℝ)^2 := by rw [← sq]; gcongr
  have shi : (k:ℝ)^2 ≤ 4^(r+1) := by rw [← sq]; gcongr
  refine ⟨div_nonneg (sq_nonneg _) logpos.le, ?_, ?_⟩
  · calc
      _ = (2*Real.log 2) * ((4:ℝ)^r / ((2*Real.log 2)*r)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div₀ (sq_nonneg _) slo logpos logupper) (by positivity)
  · calc
      _ ≤ (4:ℝ)^(r+1) / ((r:ℝ)*Real.log 2) :=
        div_le_div₀ (by positivity) shi (mul_pos hrp hl) lo
      _ = _ := by rw [pow_succ]; ring

theorem main : H1 → H2 → H3 → OMA.R_erdos_271_R1.H2 := by
  intro lower upper gap n hn a ha
  let c := fun r : ℕ =>
    ((range (2^r) ×ˢ range (2^r)).image (fun p => 2*a p.2 - a p.1)).card
  have mono : Monotone a := ha.2.2.1.monotone
  have close : ∀ᶠ r : ℕ in atTop, c r ≤ 2*a (2^r) ∧ a (2^r) ≤ 2*c r := by
    filter_upwards [eventually_ge_atTop (2*n)] with r hr
    have h : a (2^r) ≤ c r+n ∧ c r ≤ 2*a (2^r) := count_bounds n (2^r) a ha
    have h₁ : r < 2^r := Nat.lt_two_pow_self
    have h₂ : 2^r ≤ a (2^r) := ha.2.2.1.id_le _
    omega
  obtain ⟨C,N,hgap⟩ := gap n a hn ha
  have split : ∀ᶠ r : ℕ in atTop, c r ≤ C*3^r ∨ 4^r ≤ C*r*c r :=
    eventually_atTop.mpr ⟨N,hgap⟩
  rcases stabilize c (count_mono a) C split with small|large
  · left
    obtain ⟨A,M,hlo⟩ := lower n a hn ha
    apply interpolate a c _ (fun r => (3:ℝ)^r) mono close A C 1 3 3
      (by positivity) (by positivity) (by norm_num) (by norm_num)
    · filter_upwards [eventually_ge_atTop M,small] with r hr hs
      have hl : 3^r ≤ A*c r := hlo r hr
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hs⟩
    · intro r _
      rw [pow_succ,mul_comm]
    · exact fun r k _ => power_block r k
  · right
    obtain ⟨B,M,hhi⟩ := upper n a hn ha
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply interpolate a c _ (fun r => (4:ℝ)^r / r) mono close C B
      (2*Real.log 2) (4/Real.log 2) 4 (by positivity) (by positivity)
      (by positivity) (by norm_num)
    · filter_upwards [eventually_ge_atTop M,large,eventually_ge_atTop 1] with r hr hs hr1
      have hrp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have ll : (4:ℝ)^r ≤ (C:ℝ)*r*(c r : ℝ) := by exact_mod_cast hs
      have hh : r*c r ≤ B*4^r := hhi r hr
      have hh' : (r:ℝ)*(c r : ℝ) ≤ (B:ℝ)*4^r := by exact_mod_cast hh
      constructor
      · rw [div_le_iff₀ hrp, mul_right_comm]
        exact ll
      · rw [← mul_div_assoc,le_div_iff₀ hrp,mul_comm (c r : ℝ)]
        exact hh'
    · intro r hr
      have hrp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      rw [pow_succ, mul_comm ((4:ℝ)^r), ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hrp (by push_cast; linarith)
    · exact log_block

end OMA.R_erdos_271_R1_H2_R1
