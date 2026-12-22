import OMAStatements.S_mo_338867

/-! Reduce the binary quadratic forms of discriminant minus twenty-three and count the proper equivalence classes in short windows. -/

set_option maxHeartbeats 4000000 in
open Filter Set OMA.S_mo_338867 in
open scoped Topology in
open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_338867.main := by
  have L1 (f : Form) : properEq f f := by
    exact ⟨1, 0, 0, 1, by norm_num, by simp⟩

  have L2 {f g : Form} (h : properEq f g) : properEq g f := by
    obtain ⟨a, b, c, d, hd, he⟩ := h
    refine ⟨d, -b, -c, a, ?_, ?_⟩
    · linear_combination hd
    intro x y
    have hx : a * (d * x + -b * y) + b * (-c * x + a * y) = x := by
      linear_combination x * hd
    have hy : c * (d * x + -b * y) + d * (-c * x + a * y) = y := by
      linear_combination y * hd
    simpa only [hx, hy] using (he (d * x + -b * y) (-c * x + a * y)).symm

  have L3 {f g k : Form} (hfg : properEq f g) (hgk : properEq g k) :
      properEq f k := by
    obtain ⟨a, b, c, d, hd, he⟩ := hfg
    obtain ⟨p, q, r, s, hds, hes⟩ := hgk
    refine ⟨a*p+b*r, a*q+b*s, c*p+d*r, c*q+d*s, ?_, ?_⟩
    · calc
        (a*p+b*r)*(c*q+d*s) - (a*q+b*s)*(c*p+d*r) =
            (a*d-b*c)*(p*s-q*r) := by ring
        _ = 1 := by rw [hd, hds]; norm_num
    intro x y
    calc
      _ = f.eval (a*(p*x+q*y)+b*(r*x+s*y)) (c*(p*x+q*y)+d*(r*x+s*y)) := by
        congr 1 <;> ring
      _ = g.eval (p*x+q*y) (r*x+s*y) := he _ _
      _ = k.eval x y := hes _ _

  have L4 (a b c : ℤ) (ha : 0 < a) (ha2 : a ≤ 2)
      (hblo : -a < b) (hbhi : b ≤ a) (hd : b^2 - 4*a*c = -23) :
      representative ⟨a,b,c⟩ := by
    have ha' : a = 1 ∨ a = 2 := by omega
    rcases ha' with rfl | rfl
    · have hb : b = 0 ∨ b = 1 := by omega
      rcases hb with rfl | rfl
      · norm_num at hd
        omega
      · have hc : c = 6 := by norm_num at hd; omega
        subst c
        exact Or.inl rfl
    · have hb : b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases hb with rfl | rfl | rfl | rfl
      · have hc : c = 3 := by norm_num at hd; omega
        subst c
        exact Or.inr (Or.inr rfl)
      · norm_num at hd
        omega
      · have hc : c = 3 := by norm_num at hd; omega
        subst c
        exact Or.inr (Or.inl rfl)
      · norm_num at hd
        omega

  have L5 {f : Form} (hf : valid f) :
      ∃ g, representative g ∧ properEq f g := by
    classical
    let C (n : ℕ) := ∃ g : Form, valid g ∧ properEq f g ∧ g.a.toNat = n
    have hC : ∃ n, C n := ⟨f.a.toNat, f, hf, L1 f, rfl⟩
    obtain ⟨g, ⟨ha, hd⟩, he, hn⟩ := Nat.find_spec hC
    have hmin (t : Form) (ht : valid t) (h : properEq f t) : g.a ≤ t.a := by
      have hh := Nat.find_min' hC (show C t.a.toNat from ⟨t, ht, h, rfl⟩)
      have hp := ht.1
      omega
    let k := (g.a - g.b) / (2 * g.a)
    let t : Form := ⟨g.a, g.b + 2 * g.a * k, g.a * k^2 + g.b*k + g.c⟩
    have htg : properEq g t := by
      refine ⟨1, k, 0, 1, by ring, ?_⟩
      intro x y
      simp only [Form.eval, t]
      ring
    have hae : 0 < t.a := ha
    have hdt : t.b^2 - 4 * t.a * t.c = -23 := by
      simpa only [t] using (calc
        (g.b + 2 * g.a * k)^2 - 4 * g.a * (g.a * k^2 + g.b*k + g.c) =
            g.b^2 - 4*g.a*g.c := by ring
        _ = -23 := hd)
    have hfa := L3 he htg
    have hib : -t.a < t.b ∧ t.b ≤ t.a := by
      have h0 : 0 < 2 * g.a := by omega
      have h1 := Int.emod_nonneg (g.a-g.b) h0.ne'
      have h2 := Int.emod_lt_of_pos (g.a-g.b) h0
      have h3 :
          (g.a-g.b) % (2*g.a) + (2*g.a)*((g.a-g.b) / (2*g.a)) = g.a-g.b := by
        exact Int.emod_add_mul_ediv _ _
      change -g.a < g.b + 2*g.a*k ∧ g.b + 2*g.a*k ≤ g.a
      dsimp only [k]
      omega
    let u : Form := ⟨t.c, -t.b, t.a⟩
    have heq : properEq t u := by
      refine ⟨0, -1, 1, 0, by norm_num, ?_⟩
      intro x y
      simp only [Form.eval, u]
      ring
    have htc : 0 < t.c := by
      by_contra! hh
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hae.le hh, sq_nonneg t.b]
    have hu : valid u := by
      refine ⟨htc, ?_⟩
      change (-t.b)^2 - 4*t.c*t.a = -23
      linear_combination hdt
    have hac : t.a ≤ t.c := hmin u hu (L3 hfa heq)
    have hbb : t.b^2 ≤ t.a^2 := by
      nlinarith [mul_nonneg (show 0 ≤ t.a - t.b by omega)
        (show 0 ≤ t.a + t.b by omega)]
    have ha2 : t.a ≤ 2 := by
      by_contra! hh
      have hh' := mul_nonneg (show 0 ≤ t.a - 3 by omega) (show 0 ≤ t.a + 3 by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hac) hae.le]
    exact ⟨t, L4 t.a t.b t.c hae ha2 hib.1 hib.2 hdt, hfa⟩

  have L6 (x y : ℤ) (h : Q.eval x y ≤ 2) :
      y = 0 ∧ Q.eval x y = 2*x^2 := by
    have hi : 8 * Q.eval x y = (4*x+y)^2 + 23*y^2 := by
      simp only [Q, Form.eval]
      ring
    have hy : y = 0 := by
      by_contra hne
      have hh : 1 ≤ y^2 := by
        have hy' : y ≤ -1 ∨ 1 ≤ y := by omega
        rcases hy' with hy' | hy'
        · nlinarith [mul_nonneg (show 0 ≤ -y - 1 by omega) (show 0 ≤ -y + 1 by omega)]
        · nlinarith [mul_nonneg (show 0 ≤ y - 1 by omega) (show 0 ≤ y + 1 by omega)]
      nlinarith [sq_nonneg (4*x+y)]
    subst y
    exact ⟨rfl, by simp [Q, Form.eval]⟩

  have L7 : ¬ properEq Q P := by
    rintro ⟨a, b, c, d, _, he⟩
    have h : Q.eval a c = 1 := by simpa [P, Form.eval] using he 1 0
    have ⟨_, h'⟩ := L6 a c (by omega)
    omega

  have L8 : ¬ properEq Qrev P := by
    rintro ⟨a, b, c, d, _, he⟩
    have h : Q.eval (-a) c = 1 := by
      have hv : Qrev.eval a c = 1 := by simpa [P, Form.eval] using he 1 0
      convert hv using 1
      simp only [Q, Qrev, Form.eval]
      ring
    have ⟨_, h'⟩ := L6 (-a) c (by omega)
    omega

  have L9 : ¬ properEq Q Qrev := by
    rintro ⟨a, b, c, d, hd, he⟩
    have h : Q.eval a c = 2 := by simpa [Qrev, Form.eval] using he 1 0
    have ⟨hc, h'⟩ := L6 a c (by omega)
    subst c
    have hx : a = 1 ∨ a = -1 := by
      have ha : a^2 = 1 := by omega
      have hv : (a-1)*(a+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hv with h1 | h1 <;> omega
    have hodd (x y : ℤ) (hdet : x=1 ∨ x= -1) (hprod : x*y=1) : y=x := by
      rcases hdet with hh | hh <;> simp [hh] at hprod ⊢ <;> omega
    have hda : d = a := hodd a d hx (by simpa using hd)
    have hmix := he 1 1
    have hcol := he 0 1
    simp only [Q, Qrev, Form.eval] at hmix hcol
    rcases hx with hx | hx <;> rw [hda, hx] at hmix hcol <;>
      ring_nf at hmix hcol <;> omega

  have L10 {f g : Form} (hf : representative f)
      (hg : representative g) (he : properEq f g) : f = g := by
    rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl
    all_goals
      first
        | rfl | exact (L7 he).elim | exact (L7 (L2 he)).elim
        | exact (L8 he).elim | exact (L8 (L2 he)).elim
        | exact (L9 he).elim | exact (L9 (L2 he)).elim

  have L11 {f g : Form} (he : properEq f g) {n : ℕ} :
      represents f n → represents g n := by
    obtain ⟨a,b,c,d,_,h⟩ := L2 he
    rintro ⟨x,y,hxy⟩
    exact ⟨a*x+b*y,c*x+d*y, (h x y).trans hxy⟩

  have L12 {n : ℕ} (hn : represented n) :
      represents P n ∨ represents Q n := by
    obtain ⟨f, hf, hr⟩ := hn
    obtain ⟨g, hg, he⟩ := L5 hf
    have hn' := L11 he hr
    rcases hg with rfl | rfl | rfl
    · exact Or.inl hn'
    · exact Or.inr hn'
    · obtain ⟨x,y,h⟩ := hn'
      right
      refine ⟨-x,y,?_⟩
      convert h using 1
      simp only [Q, Qrev, Form.eval]
      ring

  have L13 (x y : ℤ) : P.eval (2*x) y = 2 * Q.eval x y := by
    simp only [P, Q, Form.eval]
    ring

  have L14 (x y : ℤ) :
      Q.eval (x-y) (-x-y) = 2*Q.eval x y := by
    simp only [Q, Form.eval]
    ring

  have L15 {n : ℕ} (hn : n % 2 = 0) (hr : represents P n) :
      represents Q n := by
    obtain ⟨x,y,hv⟩ := hr
    have hn' : (n : ℤ) % 2 = 0 := by omega
    have he : P.eval x y = x*(x+y) + 2*(3*y^2) := by
      simp only [P, Form.eval]
      ring
    have hm : (x*(x+y)) % 2 = 0 := by
      rw [← hv, he] at hn'
      omega
    rw [Int.mul_emod] at hm
    have hx : x % 2 = 0 ∨ (x+y) % 2 = 0 := by
      have h1 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have h2 : (x+y) % 2 = 0 ∨ (x+y) % 2 = 1 := by omega
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · rcases h2 with h2 | h2
        · exact Or.inr h2
        · norm_num [h1,h2] at hm
    have hw : ∃ w : ℤ, P.eval (2*w) y = (n : ℤ) := by
      rcases hx with hx | hx
      · exact ⟨x/2, by rw [show 2*(x/2)=x by omega, hv]⟩
      · refine ⟨(-x-y)/2, ?_⟩
        rw [show 2*((-x-y)/2) = -x-y by omega, ← hv]
        simp only [P, Form.eval]
        ring
    obtain ⟨w,hw⟩ := hw
    exact ⟨w-y,-w-y,(L14 w y).trans ((L13 w y).symm.trans hw)⟩

  have L16 (n : ℕ) : count represented n ≤ count (represents P) (2*n) := by
    classical
    unfold count windowCount
    
    let j (k : ℕ) := if k % 2 = 1 ∧ represents P k then k else 2*k
    apply card_le_card_of_injOn j
    · intro k hk
      obtain ⟨hk, hrep⟩ := mem_filter.mp hk
      have hk1 := Finset.mem_Icc.mp hk
      apply mem_filter.mpr
      by_cases h : k % 2 = 1 ∧ represents P k
      · exact ⟨Finset.mem_Icc.mpr (by simp only [j, if_pos h]; omega), by simp [j,h]⟩
      · simp only [j, if_neg h]
        refine ⟨Finset.mem_Icc.mpr (by omega), ?_⟩
        have hq : represents Q k := by
          rcases L12 hrep with hp | hq
          · have hnodd : k % 2 ≠ 1 := fun ht => h ⟨ht, hp⟩
            exact L15 (by omega) hp
          · exact hq
        obtain ⟨x,y,hxy⟩ := hq
        refine ⟨2*x,y,?_⟩
        rw [L13,hxy]
        push_cast
        ring
    · intro a ha b hb hab
      dsimp only [j] at hab
      split_ifs at hab <;> omega

  have L17 (n : ℕ) : count represented n ≤ n := by
    classical
    unfold count windowCount
    have h := card_filter_le (s := Finset.Icc 1 n) represented
    simpa using h

  have L18 {n : ℕ} (hn : 1 ≤ n) : 0 < count represented n := by
    classical
    unfold count windowCount
    apply card_pos.mpr
    refine ⟨1, mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hn⟩, ?_⟩⟩
    exact ⟨P, by norm_num [P, valid], 1,0, by norm_num [P, Form.eval]⟩

  have L19 (c₀ : ℕ) :
      ∃ n ≥ c₀, 2 * count represented n < 5 * count (represents P) n := by
    by_contra! hh
    let N := max c₀ 1
    have hN : 1 ≤ N := le_max_right _ _
    have hcut : c₀ ≤ N := le_max_left _ _
    have hd (n : ℕ) (hn : N ≤ n) : 5 * count represented n ≤ 2 * count represented (2*n) := by
      have h := hh (2*n) (by omega)
      have h' := L16 n
      omega
    
    have h16 (n : ℕ) (hn : N ≤ n) : 32 * count represented n ≤ count represented (16*n) := by
      have h1 := hd n hn
      have h2 : 5 * count represented (2*n) ≤ 2 * count represented (4*n) := by
        simpa only [← Nat.mul_assoc] using hd (2*n) (by omega)
      have h3 : 5 * count represented (4*n) ≤ 2 * count represented (8*n) := by
        simpa only [← Nat.mul_assoc] using hd (4*n) (by omega)
      have h4 : 5 * count represented (8*n) ≤ 2 * count represented (16*n) := by
        simpa only [← Nat.mul_assoc] using hd (8*n) (by omega)
      omega
    have hi (k : ℕ) : 32^k ≤ count represented (16^k*N) := by
      induction k with
      | zero => simpa using Nat.succ_le_of_lt (L18 hN)
      | succ k ih =>
        have hk : N ≤ 16^k*N := by
          exact le_mul_of_one_le_left' (Nat.one_le_pow _ _ (by norm_num))
        have hv := h16 (16^k*N) hk
        have ht := Nat.mul_le_mul_left 32 ih
        rw [pow_succ, pow_succ]
        calc
          32^k*32 = 32*32^k := Nat.mul_comm _ _
          _ ≤ count represented (16*(16^k*N)) := ht.trans hv
          _ = count represented ((16^k*16)*N) := by congr 1; ring
    have hh' := (hi N).trans (L17 (16^N*N))
    have he : 32^N = 16^N*2^N := by rw [← mul_pow]; norm_num
    rw [he] at hh'
    have hn' : 2^N ≤ N := by
      by_contra! hlt
      exact (not_lt_of_ge hh') (Nat.mul_lt_mul_of_pos_left hlt (by positivity))
    exact (not_le_of_gt (Nat.lt_two_pow_self (n := N))) hn'

  have L20 : ¬ Tendsto proportion atTop (nhds (1 / 3 : ℝ)) := by
    intro h
    have hev : ∀ᶠ n in atTop, proportion n < (2 / 5 : ℝ) :=
      h.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨c₀, hc⟩ := eventually_atTop.mp hev
    obtain ⟨n, hn, hbad⟩ := L19 (max c₀ 1)
    have hp0 := L18 (n := n) (by omega)
    have hp : (0 : ℝ) < count represented n := by exact_mod_cast hp0
    have hsmall := hc n (by omega)
    unfold proportion at hsmall
    have hsmall' := (div_lt_iff₀ hp).mp hsmall
    have hb : (2 : ℝ) * count represented n < 5 * count (represents P) n := by
      exact_mod_cast hbad
    linarith

  have L21 : valid P := by norm_num [P, valid]

  have L22 (c₀ : ℕ) :
      ∃ a ≥ c₀, 0 < a ∧
        3 ≤ windowCount (represents P) a (a+4) ∧
        windowCount (represents P) a (a+4) ≤ windowCount represented a (a+4) ∧
        3 * windowCount represented a (a+4) ≤ 5 * windowCount (represents P) a (a+4) := by
    classical
    let m := c₀ + 1
    let a := 23*m^2
    have hm : m ≤ m^2 := by
      have h := Nat.mul_le_mul_left m (show 1 ≤ m by dsimp [m]; omega)
      simpa [pow_two] using h
    have hma : m ≤ a := by dsimp only [a]; omega
    have hcut : c₀ < m := Nat.lt_succ_self c₀
    have hrep (j : ℕ) : represents P (a+j^2) := by
      refine ⟨(j:ℤ)-(m:ℤ),2*(m:ℤ),?_⟩
      dsimp only [a]
      push_cast
      simp only [P, Form.eval]
      ring
    refine ⟨a, by omega, by omega, ?_⟩
    unfold windowCount
    have hc : ({a,a+1,a+4} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp),
        card_insert_of_notMem (by simp), Finset.card_singleton]
    have hl : 3 ≤ ((Finset.Icc a (a+4)).filter (represents P)).card := by
      rw [← hc]
      apply Finset.card_le_card
      intro x hx
      rcases (show x = a ∨ x = a+1 ∨ x = a+4 by simpa using hx) with rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        refine ⟨Finset.mem_Icc.mpr (by omega), ?_⟩
        first | simpa using hrep 0 | simpa using hrep 1 | simpa using hrep 2
    have hu : ((Finset.Icc a (a+4)).filter represented).card ≤ 5 := by
      have h := card_filter_le (s := Finset.Icc a (a+4)) represented
      rw [Nat.card_Icc] at h
      omega
    have hsub : ((Finset.Icc a (a+4)).filter (represents P)).card ≤
        ((Finset.Icc a (a+4)).filter represented).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hi, hr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hi, P, L21, hr⟩
    exact ⟨hl, hsub, by omega⟩
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, L19, L20, L22⟩
  · intro g hg
    rcases hg with rfl | rfl | rfl <;> norm_num [valid, P, Q, Qrev]
  · intro f hf
    obtain ⟨g, hg, he⟩ := L5 hf
    exact ⟨g, ⟨hg, he⟩, fun k hk => L10 hk.1 hg (L3 (L2 hk.2) he)⟩
