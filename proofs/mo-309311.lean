import OMAStatements.S_mo_309311

namespace OMA.P_mo_309311

open FirstOrder Language Ordinal

private lemma add_lt_add_l (a : Ordinal.{0}) {b c : Ordinal.{0}} (h : b < c) : a + b < a + c :=
  (Ordinal.isNormal_add_right a).strictMono h

private lemma add_lt_add_l_iff (a : Ordinal.{0}) {b c : Ordinal.{0}} : a + b < a + c ↔ b < c :=
  (Ordinal.isNormal_add_right a).strictMono.lt_iff_lt

private lemma mul_lt_mul_l {a b c : Ordinal.{0}} (ha : 0 < a) (h : b < c) : a * b < a * c :=
  (Ordinal.isNormal_mul_right ha).strictMono h

private lemma mul_le_mul_l {a b c : Ordinal.{0}} (ha : 0 < a) (h : b ≤ c) : a * b ≤ a * c :=
  (Ordinal.isNormal_mul_right ha).strictMono.monotone h

private lemma sub_eq_of_add_eq {a b c : Ordinal.{0}} (h : a + b = c) : c - a = b := by
  have := Ordinal.add_sub_add_cancel a b 0; simpa [h, add_zero, sub_zero] using this

private lemma one_le_sub_of_lt {a b : Ordinal.{0}} (h : a < b) : 1 ≤ b - a :=
  Order.one_le_iff_pos.mpr (_root_.pos_iff_ne_zero.mpr fun h0 =>
    h.not_ge (Ordinal.sub_eq_zero_iff_le.mp h0))

private lemma sub_split_lt {a b c : Ordinal.{0}} (hab : a < b) (hbc : b < c) :
    c - (a + 1) = (b - (a + 1)) + 1 + (c - (b + 1)) := sub_eq_of_add_eq (by
  calc (a + 1) + ((b - (a + 1)) + 1 + (c - (b + 1)))
      = (((a + 1) + (b - (a + 1))) + 1) + (c - (b + 1)) := by simp only [add_assoc]
    _ = (b + 1) + (c - (b + 1)) := by rw [Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hab)]
    _ = c := Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hbc))

private lemma div_mod_unique {a b q s : Ordinal.{0}} (hs : s < b)
    (heq : b * q + s = a) : q = a / b ∧ s = a % b := by
  have hb : 0 < b := lt_of_le_of_lt (zero_le (a := s)) hs
  have hmod := Ordinal.mod_lt a hb.ne'; have hdiv := Ordinal.div_add_mod a b
  have hq : q = a / b := le_antisymm
    (by by_contra! hlt
        exact lt_irrefl a (lt_of_lt_of_le (by
          rw [← hdiv]; calc b * (a / b) + a % b < b * (a / b) + b := add_lt_add_l _ hmod
            _ = b * (a / b + 1) := by rw [mul_add, mul_one]
            _ ≤ b * q := mul_le_mul_l hb (Order.add_one_le_of_lt hlt)) (heq ▸ le_self_add)))
    (by by_contra! hlt
        exact lt_irrefl a (lt_of_lt_of_le (by
          conv_lhs => rw [← heq]
          calc b * q + s < b * q + b := add_lt_add_l _ hs
            _ = b * (q + 1) := by rw [mul_add, mul_one]
            _ ≤ b * (a / b) := mul_le_mul_l hb (Order.add_one_le_of_lt hlt)) (hdiv ▸ le_self_add)))
  exact ⟨hq, add_left_cancel (by have h' := heq.trans hdiv.symm; rwa [← hq] at h')⟩

private def EquivOrd (r : ℕ) (a b : Ordinal.{0}) : Prop :=
  (a < ω ^ (r : Ordinal.{0}) ↔ b < ω ^ (r : Ordinal.{0})) ∧
    a % ω ^ (r : Ordinal.{0}) = b % ω ^ (r : Ordinal.{0})

private lemma equivOrd_refl (r : ℕ) (a : Ordinal.{0}) : EquivOrd r a a := ⟨Iff.rfl, rfl⟩
private lemma equivOrd_symm {r : ℕ} {a b : Ordinal.{0}} (h : EquivOrd r a b) : EquivOrd r b a :=
  ⟨h.1.symm, h.2.symm⟩
private lemma equivOrd_eq_of_lt {r : ℕ} {a b : Ordinal.{0}} (h : EquivOrd r a b)
    (ha : a < ω ^ (r : Ordinal.{0})) : a = b := by
  rw [← Ordinal.mod_eq_of_lt ha, ← Ordinal.mod_eq_of_lt (h.1.mp ha), h.2]

private lemma one_lt_opow {b : Ordinal.{0}} (hb : 0 < b) : (1 : Ordinal.{0}) < ω ^ b := by
  calc (1 : Ordinal.{0}) = ω ^ (0 : Ordinal.{0}) := (Ordinal.opow_zero _).symm
    _ < ω ^ b := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hb

private lemma equivOrd_succ {r : ℕ} {a b : Ordinal.{0}} (h : EquivOrd (r + 1) a b) : EquivOrd r a b := by
  let w : Ordinal.{0} := ω ^ (r : Ordinal.{0})
  let W : Ordinal.{0} := ω ^ ((r + 1 : ℕ) : Ordinal.{0})
  have hW : W = w * ω := by dsimp [W, w]; rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
  have hw_pos : 0 < w := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hw_le_W : w ≤ W := hW ▸ Ordinal.le_mul_left w Ordinal.omega0_pos
  have mod_w : ∀ x : Ordinal.{0}, x % w = (x % W) % w := fun x =>
    (@div_mod_unique x w (ω * (x / W) + (x % W) / w) ((x % W) % w) (Ordinal.mod_lt _ hw_pos.ne') (by
      rw [mul_add, add_assoc, Ordinal.div_add_mod, ← mul_assoc, ← hW, Ordinal.div_add_mod])).2.symm
  have lt_w_iff : ∀ x : Ordinal.{0}, x < w ↔ x < W ∧ x % W < w := fun x =>
    ⟨fun hx => ⟨lt_of_lt_of_le hx hw_le_W, (Ordinal.mod_eq_of_lt (lt_of_lt_of_le hx hw_le_W)).symm ▸ hx⟩,
     fun ⟨hxW, hxm⟩ => by rwa [Ordinal.mod_eq_of_lt hxW] at hxm⟩
  exact ⟨by rw [lt_w_iff a, lt_w_iff b, h.1, h.2], by rw [mod_w a, mod_w b, h.2]⟩

private lemma equivOrd_add_one_add {r : ℕ} {u₁ u₂ v₁ v₂ : Ordinal.{0}}
    (hu : EquivOrd r u₁ u₂) (hv : EquivOrd r v₁ v₂) :
    EquivOrd r (u₁ + 1 + v₁) (u₂ + 1 + v₂) := by
  rcases r with _ | r
  · refine ⟨iff_of_false ?_ ?_, by simp [Ordinal.opow_zero]⟩ <;>
      · rw [Nat.cast_zero, Ordinal.opow_zero]; exact not_lt.mpr (le_trans le_add_self le_self_add)
  · let w : Ordinal.{0} := ω ^ ((r + 1 : ℕ) : Ordinal.{0})
    have hw_pos : 0 < w := Ordinal.opow_pos _ Ordinal.omega0_pos
    have hpr := Ordinal.isPrincipal_add_omega0_opow ((r + 1 : ℕ) : Ordinal.{0})
    have h1w : (1 : Ordinal.{0}) < w := one_lt_opow (by positivity)
    by_cases hv_lt : v₁ < w
    · have hv_eq : v₁ = v₂ := equivOrd_eq_of_lt hv hv_lt
      by_cases hu_lt : u₁ < w
      · rw [equivOrd_eq_of_lt hu hu_lt, hv_eq]; exact equivOrd_refl _ _
      · have form : ∀ u v : Ordinal.{0}, w ≤ u → v < w →
            ¬ (u + 1 + v < w) ∧ (u + 1 + v) % w = u % w + 1 + v := fun u v huw hvw =>
          ⟨not_lt.mpr (le_trans huw (le_trans le_self_add le_self_add)),
           (@div_mod_unique (u + 1 + v) w (u / w) (u % w + 1 + v)
             (hpr (hpr (Ordinal.mod_lt u hw_pos.ne') h1w) hvw)
             (by rw [← add_assoc, ← add_assoc, Ordinal.div_add_mod])).2.symm⟩
        have f1 := form u₁ v₁ (not_lt.mp hu_lt) hv_lt
        have f2 := form u₂ v₂ (not_lt.mp fun h => hu_lt (hu.1.mpr h)) (hv_eq ▸ hv_lt)
        exact ⟨iff_of_false f1.1 f2.1, by rw [f1.2, f2.2, hu.2, hv_eq]⟩
    · have form : ∀ u v : Ordinal.{0}, w ≤ v → ¬ (u + 1 + v < w) ∧ (u + 1 + v) % w = v % w := fun u v hvw =>
        ⟨not_lt.mpr (le_trans hvw le_add_self),
         (@div_mod_unique (u + 1 + v) w (u / w + v / w) (v % w) (Ordinal.mod_lt v hw_pos.ne') (by
           have hq1 : w ≤ w * (v / w) := Ordinal.le_mul_left w ((Ordinal.div_pos hw_pos.ne').mpr hvw)
           calc w * (u / w + v / w) + v % w = w * (u / w) + w * (v / w) + v % w := by rw [mul_add]
             _ = w * (u / w) + ((u % w + 1) + w * (v / w)) + v % w := by
                 rw [Ordinal.add_of_omega0_opow_le (hpr (Ordinal.mod_lt u hw_pos.ne') h1w) hq1]
             _ = (w * (u / w) + u % w) + 1 + (w * (v / w) + v % w) := by simp only [add_assoc]
             _ = u + 1 + v := by rw [Ordinal.div_add_mod, Ordinal.div_add_mod])).2.symm⟩
      have f1 := form u₁ v₁ (not_lt.mp hv_lt)
      have f2 := form u₂ v₂ (not_lt.mp fun h => hv_lt (hv.1.mpr h))
      exact ⟨iff_of_false f1.1 f2.1, by rw [f1.2, f2.2, hv.2]⟩

private lemma equivOrd_split {r : ℕ} {a b x : Ordinal.{0}}
    (h : EquivOrd (r + 1) a b) (hxa : x < a) :
    ∃ y < b, EquivOrd r x y ∧ EquivOrd r (a - (x + 1)) (b - (y + 1)) := by
  let W : Ordinal.{0} := ω ^ ((r + 1 : ℕ) : Ordinal.{0})
  let w : Ordinal.{0} := ω ^ (r : Ordinal.{0})
  have hW : W = w * ω := by dsimp [W, w]; rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
  have hw_pos : 0 < w := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hW_pos : 0 < W := Ordinal.opow_pos _ Ordinal.omega0_pos
  have h1W : (1 : Ordinal.{0}) < W := one_lt_opow (by positivity)
  have hW_pr := Ordinal.isPrincipal_add_omega0_opow ((r + 1 : ℕ) : Ordinal.{0})
  by_cases ha_lt : a < W
  · rw [equivOrd_eq_of_lt h ha_lt] at hxa ⊢; exact ⟨x, hxa, equivOrd_refl _ _, equivOrd_refl _ _⟩
  · have hb_ge : W ≤ b := not_lt.mp (fun h' => ha_lt (h.1.mpr h'))
    by_cases hx_lt : x < W
    · have hx1 : x + 1 < W := hW_pr hx_lt h1W
      refine ⟨x, lt_of_lt_of_le hx_lt hb_ge, equivOrd_refl _ _, ?_⟩
      rw [sub_eq_of_add_eq (Ordinal.add_of_omega0_opow_le hx1 (not_lt.mp ha_lt)),
        sub_eq_of_add_eq (Ordinal.add_of_omega0_opow_le hx1 hb_ge)]; exact equivOrd_succ h
    · by_cases hxq : W * (a / W) ≤ x
      · set t := x - W * (a / W); have hxt : W * (a / W) + t = x := Ordinal.add_sub_cancel_of_le hxq
        have hts : t < a % W := by rw [← add_lt_add_l_iff (W * (a / W)), hxt, Ordinal.div_add_mod]; exact hxa
        set y := W * (b / W) + t; have htW : t < W := lt_trans hts (Ordinal.mod_lt a hW_pos.ne')
        have hxy : EquivOrd (r + 1) x y :=
          ⟨iff_of_false hx_lt (not_lt.mpr (le_trans (Ordinal.le_mul_left W ((Ordinal.div_pos hW_pos.ne').mpr hb_ge)) le_self_add)),
           by rw [(@div_mod_unique x W (a / W) t htW hxt).2.symm, (@div_mod_unique y W (b / W) t htW rfl).2.symm]⟩
        have hsub : a - (x + 1) = b - (y + 1) := by
          have heq1 : a - (x + 1) = a % W - (t + 1) := by
            nth_rw 1 [← Ordinal.div_add_mod a W]; rw [← hxt, add_assoc, Ordinal.add_sub_add_cancel]
          have heq2 : b - (y + 1) = b % W - (t + 1) := by
            nth_rw 1 [← Ordinal.div_add_mod b W]
            rw [show y + 1 = W * (b / W) + (t + 1) from add_assoc _ _ _, Ordinal.add_sub_add_cancel]
          rw [heq1, heq2, h.2]
        exact ⟨y, by calc y < W * (b / W) + a % W := add_lt_add_l _ hts
          _ = b := by rw [h.2, Ordinal.div_add_mod], equivOrd_succ hxy, hsub ▸ equivOrd_refl _ _⟩
      · set y := w * 1 + x % w
        have hyW : y < W := by
          rw [hW]; calc w * 1 + x % w < w * 1 + w := add_lt_add_l _ (Ordinal.mod_lt x hw_pos.ne')
            _ = w * (2 : ℕ) := by rw [Nat.cast_ofNat, Ordinal.mul_two, mul_one]
            _ < w * ω := mul_lt_mul_l hw_pos (Ordinal.natCast_lt_omega0 2)
        have hw_le_W : w ≤ W := hW ▸ Ordinal.le_mul_left w Ordinal.omega0_pos
        have hxy : EquivOrd r x y :=
          ⟨iff_of_false (not_lt.mpr (le_trans hw_le_W (not_lt.mp hx_lt)))
            (not_lt.mpr (le_trans (Ordinal.le_mul_left w zero_lt_one) le_self_add)),
           (@div_mod_unique y w 1 (x % w) (Ordinal.mod_lt x hw_pos.ne') rfl).2⟩
        have hqx_lt : x / W < a / W := (Ordinal.lt_mul_iff_div_lt hW_pos.ne').mp (lt_of_not_ge hxq)
        have hdiff_pos : 0 < a / W - x / W := Order.one_le_iff_pos.mp (one_le_sub_of_lt hqx_lt)
        have hsub_a : a - (x + 1) = W * (a / W - x / W) + a % W := sub_eq_of_add_eq (by
          calc (x + 1) + (W * (a / W - x / W) + a % W)
              = (W * (x / W) + x % W + 1) + (W * (a / W - x / W) + a % W) := by rw [Ordinal.div_add_mod]
            _ = W * (x / W) + ((x % W + 1) + W * (a / W - x / W)) + a % W := by simp only [add_assoc]
            _ = W * (x / W) + W * (a / W - x / W) + a % W := by
                rw [Ordinal.add_of_omega0_opow_le (hW_pr (Ordinal.mod_lt x hW_pos.ne') h1W) (Ordinal.le_mul_left W hdiff_pos)]
            _ = W * (a / W) + a % W := by rw [← mul_add, Ordinal.add_sub_cancel_of_le hqx_lt.le]
            _ = a := Ordinal.div_add_mod a W)
        have hsub_b : b - (y + 1) = b := sub_eq_of_add_eq (Ordinal.add_of_omega0_opow_le (hW_pr hyW h1W) hb_ge)
        refine ⟨y, lt_of_lt_of_le hyW hb_ge, hxy, equivOrd_succ ?_⟩
        rw [hsub_a, hsub_b]
        exact ⟨iff_of_false (not_lt.mpr (le_trans (Ordinal.le_mul_left W hdiff_pos) le_self_add)) (not_lt.mpr hb_ge),
          by rw [(@div_mod_unique (W * (a / W - x / W) + a % W) W (a / W - x / W) (a % W)
                   (Ordinal.mod_lt a hW_pos.ne') rfl).2.symm, h.2]⟩

private lemma opow_omega0_lt_aleph1 : (ω ^ ω : Ordinal.{0}) < (Cardinal.aleph 1).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_opow_omega0 Ordinal.one_lt_omega0, Ordinal.card_omega0, max_self]
  exact Cardinal.aleph0_lt_aleph_one

private noncomputable def jOrd (α : Ordinal.{0}) : Ordinal.{0} :=
  if α < ω ^ ω then α else ω ^ ω * (1 + α / ω ^ ω) + α % ω ^ ω

private lemma jOrd_lt_aleph1 {α : Ordinal.{0}} (hα : α < (Cardinal.aleph 1).ord) :
    jOrd α < (Cardinal.aleph 1).ord := by
  by_cases h : α < ω ^ ω
  · simp only [jOrd, h, ↓reduceIte]; exact hα
  · simp only [jOrd, h, ↓reduceIte]; rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_mul, Ordinal.card_add, Ordinal.card_one]
    have hca : α.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hα
    have hd_le : α / ω ^ ω ≤ α := Ordinal.div_le_of_le_mul (Ordinal.le_mul_right α (Ordinal.opow_pos _ Ordinal.omega0_pos))
    exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1)
      (Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_aleph 1) (Cardinal.lt_ord.mp opow_omega0_lt_aleph1)
        (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1)
          (lt_trans Cardinal.one_lt_aleph0 Cardinal.aleph0_lt_aleph_one) ((Ordinal.card_le_card hd_le).trans_lt hca)))
      ((Ordinal.card_le_card (Ordinal.mod_le α _)).trans_lt hca)

private lemma jOrd_strictMono : StrictMono jOrd := by
  intro α β hab; have hw : (0 : Ordinal.{0}) < ω ^ ω := Ordinal.opow_pos _ Ordinal.omega0_pos
  by_cases hα : α < ω ^ ω <;> by_cases hβ : β < ω ^ ω
  · simp [jOrd, hα, hβ, hab]
  · simp only [jOrd, hα, hβ, ↓reduceIte]
    exact lt_of_lt_of_le hα (le_trans (Ordinal.le_mul_left _ (lt_of_lt_of_le (by simp) le_self_add)) le_self_add)
  · exact absurd (lt_trans hab hβ) hα
  · simp only [jOrd, hα, hβ, ↓reduceIte]
    rcases lt_or_eq_of_le (Ordinal.div_le_left hab.le (ω ^ ω)) with hq | hq
    · calc ω ^ ω * (1 + α / ω ^ ω) + α % ω ^ ω
          < ω ^ ω * (1 + α / ω ^ ω) + ω ^ ω := add_lt_add_l _ (Ordinal.mod_lt _ hw.ne')
        _ = ω ^ ω * ((1 + α / ω ^ ω) + 1) := by conv_rhs => rw [mul_add, mul_one]
        _ ≤ ω ^ ω * (1 + β / ω ^ ω) := mul_le_mul_l hw (Order.add_one_le_of_lt ((add_lt_add_l_iff 1).mpr hq))
        _ ≤ ω ^ ω * (1 + β / ω ^ ω) + β % ω ^ ω := le_self_add
    · rw [hq]; refine add_lt_add_l _ ?_
      rwa [← add_lt_add_l_iff (ω ^ ω * (α / ω ^ ω)), Ordinal.div_add_mod, hq, Ordinal.div_add_mod]

private lemma equivOrd_jOrd (r : ℕ) (α : Ordinal.{0}) : EquivOrd r α (jOrd α) := by
  by_cases h : α < ω ^ ω
  · simp [jOrd, h, equivOrd_refl]
  · simp only [jOrd, h, ↓reduceIte]; set w : Ordinal.{0} := ω ^ (r : Ordinal.{0})
    have hw_pos : 0 < w := Ordinal.opow_pos _ Ordinal.omega0_pos
    have hw_le : w ≤ ω ^ ω := Ordinal.opow_le_opow_right Ordinal.omega0_pos (Ordinal.natCast_lt_omega0 r).le
    have hmod_eq : ∀ q, (ω ^ ω * q + α % ω ^ ω) % w = (α % ω ^ ω) % w := fun q =>
      (@div_mod_unique (ω ^ ω * q + α % ω ^ ω) w (ω ^ ω * q + (α % ω ^ ω) / w) ((α % ω ^ ω) % w)
        (Ordinal.mod_lt _ hw_pos.ne') (by
          rw [mul_add, add_assoc, Ordinal.div_add_mod, ← mul_assoc, ← Ordinal.opow_add, Ordinal.natCast_add_omega0])).2.symm
    refine ⟨iff_of_false (not_lt.mpr (le_trans hw_le (not_lt.mp h)))
      (not_lt.mpr (le_trans hw_le (le_trans (Ordinal.le_mul_left _ (lt_of_lt_of_le (by simp) le_self_add)) le_self_add))), ?_⟩
    nth_rw 1 [← Ordinal.div_add_mod α (ω ^ ω)]; rw [hmod_eq, hmod_eq]

private lemma equivOrd_jOrd_sub (r : ℕ) {α β : Ordinal.{0}} (hab : α < β) :
    EquivOrd r (β - (α + 1)) (jOrd β - (jOrd α + 1)) := by
  have hw : (0 : Ordinal.{0}) < ω ^ ω := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hpr := Ordinal.isPrincipal_add_omega0_opow ω; have h1w : (1 : Ordinal.{0}) < ω ^ ω := one_lt_opow Ordinal.omega0_pos
  by_cases hβ : β < ω ^ ω
  · simp [jOrd, lt_trans hab hβ, hβ, equivOrd_refl]
  · by_cases hα : α < ω ^ ω
    · simp only [jOrd, hα, hβ, ↓reduceIte]
      have hjβ : ω ^ ω ≤ ω ^ ω * (1 + β / ω ^ ω) + β % ω ^ ω :=
        le_trans (Ordinal.le_mul_left _ (lt_of_lt_of_le (by simp) le_self_add)) le_self_add
      rw [sub_eq_of_add_eq (Ordinal.add_of_omega0_opow_le (hpr hα h1w) (not_lt.mp hβ)),
        sub_eq_of_add_eq (Ordinal.add_of_omega0_opow_le (hpr hα h1w) hjβ)]
      have he := equivOrd_jOrd r β; simp only [jOrd, hβ, ↓reduceIte] at he; exact he
    · simp only [jOrd, hα, hβ, ↓reduceIte]
      rcases lt_or_eq_of_le (Ordinal.div_le_left hab.le (ω ^ ω)) with hq | hq
      · have sub_form : ∀ q₁ q₂, q₁ < q₂ → (ω ^ ω * q₂ + β % ω ^ ω) - ((ω ^ ω * q₁ + α % ω ^ ω) + 1) =
            ω ^ ω * (q₂ - q₁) + β % ω ^ ω := fun q₁ q₂ hlt => sub_eq_of_add_eq (by
          have hd : 0 < q₂ - q₁ := Order.one_le_iff_pos.mp (one_le_sub_of_lt hlt)
          calc (ω ^ ω * q₁ + α % ω ^ ω + 1) + (ω ^ ω * (q₂ - q₁) + β % ω ^ ω)
              = ω ^ ω * q₁ + ((α % ω ^ ω + 1) + ω ^ ω * (q₂ - q₁)) + β % ω ^ ω := by simp only [add_assoc]
            _ = ω ^ ω * q₁ + ω ^ ω * (q₂ - q₁) + β % ω ^ ω := by
                rw [Ordinal.add_of_omega0_opow_le (hpr (Ordinal.mod_lt α hw.ne') h1w) (Ordinal.le_mul_left _ hd)]
            _ = ω ^ ω * q₂ + β % ω ^ ω := by rw [← mul_add, Ordinal.add_sub_cancel_of_le hlt.le])
        have lhs : β - (α + 1) = ω ^ ω * (β / ω ^ ω - α / ω ^ ω) + β % ω ^ ω := by
          conv_lhs => rw [← Ordinal.div_add_mod β (ω ^ ω), ← Ordinal.div_add_mod α (ω ^ ω)]; exact sub_form _ _ hq
        have rhs : (ω ^ ω * (1 + β / ω ^ ω) + β % ω ^ ω) - ((ω ^ ω * (1 + α / ω ^ ω) + α % ω ^ ω) + 1) =
            ω ^ ω * (β / ω ^ ω - α / ω ^ ω) + β % ω ^ ω := by
          rw [sub_form _ _ ((add_lt_add_l_iff 1).mpr hq), Ordinal.add_sub_add_cancel]
        rw [lhs, rhs]; exact equivOrd_refl _ _
      · have lhs : β - (α + 1) = β % ω ^ ω - (α % ω ^ ω + 1) := by
          conv_lhs => rw [← Ordinal.div_add_mod β (ω ^ ω), ← Ordinal.div_add_mod α (ω ^ ω)]
          rw [hq, add_assoc, Ordinal.add_sub_add_cancel]
        rw [lhs, hq, add_assoc, Ordinal.add_sub_add_cancel]; exact equivOrd_refl _ _

private def TupleEquiv (r : ℕ) {ι : Type*} (a b : ι → S_mo_309311.Omega1) : Prop :=
  (∀ i j, (a i).1 < (a j).1 ↔ (b i).1 < (b j).1) ∧ (∀ i, EquivOrd r (a i).1 (b i).1) ∧
  (∀ i j, (a i).1 < (a j).1 → EquivOrd r ((a j).1 - ((a i).1 + 1)) ((b j).1 - ((b i).1 + 1)))

private lemma tupleEquiv_le {r r' : ℕ} {ι : Type*} {a b : ι → S_mo_309311.Omega1}
    (hrr : r' ≤ r) (h : TupleEquiv r a b) : TupleEquiv r' a b := by
  induction r with
  | zero => obtain rfl : r' = 0 := Nat.le_zero.mp hrr; exact h
  | succ r ih =>
    rcases eq_or_lt_of_le hrr with rfl | hlt; exact h
    exact ih (Nat.lt_succ_iff.mp hlt) ⟨h.1, fun i => equivOrd_succ (h.2.1 i), fun i j hij => equivOrd_succ (h.2.2 i j hij)⟩

private lemma tupleEquiv_symm {r : ℕ} {ι : Type*} {a b : ι → S_mo_309311.Omega1}
    (h : TupleEquiv r a b) : TupleEquiv r b a :=
  ⟨fun i j => (h.1 i j).symm, fun i => equivOrd_symm (h.2.1 i), fun i j hij => equivOrd_symm (h.2.2 i j ((h.1 i j).mpr hij))⟩

private lemma tupleEquiv_step {r n l : ℕ} {a b : Fin n ⊕ Fin l → S_mo_309311.Omega1}
    (h : TupleEquiv (r + 1) a b) (x : S_mo_309311.Omega1) :
    ∃ y : S_mo_309311.Omega1, TupleEquiv r
      (Sum.elim (fun k => a (Sum.inl k)) (Fin.snoc (fun k => a (Sum.inr k)) x))
      (Sum.elim (fun k => b (Sum.inl k)) (Fin.snoc (fun k => b (Sum.inr k)) y)) := by
  have h_eq : ∀ {i j}, (a i).1 = (a j).1 → (b i).1 = (b j).1 := fun {i j} hij =>
    le_antisymm (not_lt.mp fun h' => absurd ((h.1 j i).mpr h') (not_lt.mpr hij.le))
      (not_lt.mp fun h' => absurd ((h.1 i j).mpr h') (not_lt.mpr hij.ge))
  let a' := Option.elim' x a
  let lift : Fin n ⊕ Fin (l + 1) → Option (Fin n ⊕ Fin l)
    | Sum.inl k => some (Sum.inl k) | Sum.inr k => Fin.lastCases none (fun j => some (Sum.inr j)) k
  have ha_eq : ∀ k, (Sum.elim (fun k => a (Sum.inl k)) (Fin.snoc (fun k => a (Sum.inr k)) x)) k = a' (lift k) := by
    rintro (k | k); rfl; induction k using Fin.lastCases with | last => simp [lift, a', Fin.snoc_last] | cast j => simp [lift, a', Fin.snoc_castSucc]
  suffices hopt : ∃ y, TupleEquiv r a' (Option.elim' y b) by
    obtain ⟨y, hy⟩ := hopt
    have hb_eq : ∀ k, (Sum.elim (fun k => b (Sum.inl k)) (Fin.snoc (fun k => b (Sum.inr k)) y)) k = Option.elim' y b (lift k) := by
      rintro (k | k); rfl; induction k using Fin.lastCases with | last => simp [lift, Fin.snoc_last] | cast j => simp [lift, Fin.snoc_castSucc]
    exact ⟨y, fun i j => by simp only [ha_eq, hb_eq]; exact hy.1 _ _,
      fun i => by simp only [ha_eq, hb_eq]; exact hy.2.1 _,
      fun i j hij => by simp only [ha_eq, hb_eq] at hij ⊢; exact hy.2.2 _ _ hij⟩
  have mk_te : ∀ y : S_mo_309311.Omega1,
      (∀ i, (a i).1 < x.1 ↔ (b i).1 < y.1) → (∀ i, x.1 < (a i).1 ↔ y.1 < (b i).1) → EquivOrd r x.1 y.1 →
      (∀ i, (a i).1 < x.1 → EquivOrd r (x.1 - ((a i).1 + 1)) (y.1 - ((b i).1 + 1))) →
      (∀ i, x.1 < (a i).1 → EquivOrd r ((a i).1 - (x.1 + 1)) ((b i).1 - (y.1 + 1))) →
      TupleEquiv r a' (Option.elim' y b) := fun y h1 h2 h3 h4 h5 =>
    let hr := tupleEquiv_le (Nat.le_succ r) h
    ⟨by rintro (none | i) (none | j); simp; exact h2 j; exact h1 i; exact hr.1 i j,
     by rintro (none | i); exact h3; exact hr.2.1 i,
     by rintro (none | i) (none | j) hij; exact absurd hij (lt_irrefl _); exact h5 j hij; exact h4 i hij; exact hr.2.2 i j hij⟩
  by_cases heq : ∃ i, (a i).1 = x.1
  · obtain ⟨i₀, hi₀⟩ := heq
    exact ⟨b i₀, mk_te (b i₀) (fun i => hi₀ ▸ h.1 i i₀) (fun i => hi₀ ▸ h.1 i₀ i)
      (hi₀ ▸ equivOrd_succ (h.2.1 i₀)) (fun i hi => hi₀ ▸ equivOrd_succ (h.2.2 i i₀ (hi₀ ▸ hi)))
      (fun i hi => hi₀ ▸ equivOrd_succ (h.2.2 i₀ i (hi₀ ▸ hi)))⟩
  · have hne : ∀ i, (a i).1 ≠ x.1 := fun i hi => heq ⟨i, hi⟩
    let s := Finset.univ.image (fun i : Fin n ⊕ Fin l => (a i).1)
    let slt := s.filter (· < x.1); let sgt := s.filter (x.1 < ·)
    by_cases hlt_ne : slt.Nonempty <;> by_cases hgt_ne : sgt.Nonempty
    · have hm₀ := slt.max'_mem hlt_ne
      obtain ⟨i₀, _, hi₀m⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm₀).1
      have hi₀_lt : (a i₀).1 < x.1 := hi₀m ▸ (Finset.mem_filter.mp hm₀).2
      have hi₀_max : ∀ i, (a i).1 < x.1 → (a i).1 ≤ (a i₀).1 := fun i hi =>
        hi₀m ▸ Finset.le_max' slt _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩)
      have hm₁ := sgt.min'_mem hgt_ne
      obtain ⟨i₁, _, hi₁m⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm₁).1
      have hi₁_gt : x.1 < (a i₁).1 := hi₁m ▸ (Finset.mem_filter.mp hm₁).2
      have hi₁_min : ∀ i, x.1 < (a i).1 → (a i₁).1 ≤ (a i).1 := fun i hi =>
        hi₁m ▸ Finset.min'_le sgt _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩)
      have hi₀₁ : (a i₀).1 < (a i₁).1 := lt_trans hi₀_lt hi₁_gt
      have hbi₀₁ : (b i₀).1 < (b i₁).1 := (h.1 i₀ i₁).mp hi₀₁
      set u := x.1 - ((a i₀).1 + 1)
      have hu_lt : u < (a i₁).1 - ((a i₀).1 + 1) := by
        rwa [← add_lt_add_l_iff ((a i₀).1 + 1), Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hi₀_lt),
          Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hi₀₁)]
      obtain ⟨w, hw_lt, huw, hrem⟩ := equivOrd_split (h.2.2 i₀ i₁ hi₀₁) hu_lt
      have hy_lt : (b i₀).1 + 1 + w < (b i₁).1 := by
        have := add_lt_add_l ((b i₀).1 + 1) hw_lt
        rwa [Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hbi₀₁)] at this
      let y : S_mo_309311.Omega1 := ⟨(b i₀).1 + 1 + w, lt_trans hy_lt (b i₁).2⟩
      have hbi₀_y : (b i₀).1 < y.1 := lt_of_lt_of_le (Order.lt_succ _) le_self_add
      have hsub_y : y.1 - ((b i₀).1 + 1) = w := sub_eq_of_add_eq rfl
      have hsub_yb : (b i₁).1 - (y.1 + 1) = ((b i₁).1 - ((b i₀).1 + 1)) - (w + 1) := by
        rw [sub_split_lt hbi₀_y hy_lt, hsub_y]; exact (sub_eq_of_add_eq rfl).symm
      have hsub_xa : (a i₁).1 - (x.1 + 1) = ((a i₁).1 - ((a i₀).1 + 1)) - (u + 1) := by
        rw [sub_split_lt hi₀_lt hi₁_gt]; exact (sub_eq_of_add_eq rfl).symm
      refine ⟨y, mk_te y
        (fun i => ⟨fun hi => by rcases eq_or_lt_of_le (hi₀_max i hi) with h' | h'; rw [h_eq h']; exact hbi₀_y; exact lt_trans ((h.1 i i₀).mp h') hbi₀_y,
          fun hi => by by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with h' | h'; exact hne i h'.symm
                       exact absurd (lt_of_le_of_lt (not_lt.mp fun h'' => absurd ((h.1 i i₁).mpr h'') (not_lt.mpr (hi₁_min i h'))) hi) (not_lt.mpr hy_lt.le)⟩)
        (fun i => ⟨fun hi => by rcases eq_or_lt_of_le (hi₁_min i hi) with h' | h'; rw [h_eq h'.symm]; exact hy_lt; exact lt_trans hy_lt ((h.1 i₁ i).mp h'),
          fun hi => by by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with h' | h'; exact hne i h'
                       exact absurd (lt_of_le_of_lt (not_lt.mp fun h'' => absurd ((h.1 i₀ i).mpr h'') (not_lt.mpr (hi₀_max i h'))) hbi₀_y) (not_lt.mpr hi.le)⟩)
        (by rw [← Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hi₀_lt)]; exact equivOrd_add_one_add (equivOrd_succ (h.2.1 i₀)) huw)
        (fun i hi => by
          rcases eq_or_lt_of_le (hi₀_max i hi) with h' | h'
          · rw [h', h_eq h', hsub_y]; exact huw
          · rw [sub_split_lt h' hi₀_lt, sub_split_lt ((h.1 i i₀).mp h') hbi₀_y, hsub_y]
            exact equivOrd_add_one_add (equivOrd_succ (h.2.2 i i₀ h')) huw)
        (fun i hi => by
          rcases eq_or_lt_of_le (hi₁_min i hi) with h' | h'
          · rw [← h', h_eq h'.symm, hsub_xa, hsub_yb]; exact hrem
          · rw [sub_split_lt hi₁_gt h', sub_split_lt hy_lt ((h.1 i₁ i).mp h'), hsub_xa, hsub_yb]
            exact equivOrd_add_one_add hrem (equivOrd_succ (h.2.2 i₁ i h')))⟩
    · have hm₀ := slt.max'_mem hlt_ne
      obtain ⟨i₀, _, hi₀m⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm₀).1
      have hi₀_lt : (a i₀).1 < x.1 := hi₀m ▸ (Finset.mem_filter.mp hm₀).2
      have hi₀_max : ∀ i, (a i).1 < x.1 → (a i).1 ≤ (a i₀).1 := fun i hi =>
        hi₀m ▸ Finset.le_max' slt _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩)
      have ha_all : ∀ i, (a i).1 < x.1 := fun i => by
        by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with h' | h'; exact hne i h'.symm
        exact hgt_ne ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h'⟩⟩
      set u := x.1 - ((a i₀).1 + 1)
      have hy_lt1 : (b i₀).1 + 1 + u < (Cardinal.aleph 1).ord := by
        rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_add, Ordinal.card_one]
        exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1)
          (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) (Cardinal.lt_ord.mp (b i₀).2)
            (lt_trans Cardinal.one_lt_aleph0 Cardinal.aleph0_lt_aleph_one))
          ((Ordinal.card_le_card (Ordinal.sub_le_self _ _)).trans_lt (Cardinal.lt_ord.mp x.2))
      let y : S_mo_309311.Omega1 := ⟨(b i₀).1 + 1 + u, hy_lt1⟩
      have hbi₀_y : (b i₀).1 < y.1 := lt_of_lt_of_le (Order.lt_succ _) le_self_add
      have hsub_y : y.1 - ((b i₀).1 + 1) = u := sub_eq_of_add_eq rfl
      have hby_all : ∀ i, (b i).1 < y.1 := fun i => by
        rcases eq_or_lt_of_le (hi₀_max i (ha_all i)) with h' | h'
        · rw [h_eq h']; exact hbi₀_y
        · exact lt_trans ((h.1 i i₀).mp h') hbi₀_y
      refine ⟨y, mk_te y (fun i => iff_of_true (ha_all i) (hby_all i))
        (fun i => iff_of_false (not_lt.mpr (ha_all i).le) (not_lt.mpr (hby_all i).le))
        (by rw [← Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hi₀_lt)]; exact equivOrd_add_one_add (equivOrd_succ (h.2.1 i₀)) (equivOrd_refl _ _))
        (fun i hi => by
          rcases eq_or_lt_of_le (hi₀_max i hi) with h' | h'
          · rw [h', h_eq h', hsub_y]; exact equivOrd_refl _ _
          · rw [sub_split_lt h' hi₀_lt, sub_split_lt ((h.1 i i₀).mp h') hbi₀_y, hsub_y]
            exact equivOrd_add_one_add (equivOrd_succ (h.2.2 i i₀ h')) (equivOrd_refl _ _))
        (fun i hi => absurd hi (not_lt.mpr (ha_all i).le))⟩
    · have hm₁ := sgt.min'_mem hgt_ne
      obtain ⟨i₁, _, hi₁m⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm₁).1
      have hi₁_gt : x.1 < (a i₁).1 := hi₁m ▸ (Finset.mem_filter.mp hm₁).2
      have hi₁_min : ∀ i, x.1 < (a i).1 → (a i₁).1 ≤ (a i).1 := fun i hi =>
        hi₁m ▸ Finset.min'_le sgt _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩)
      have ha_all : ∀ i, x.1 < (a i).1 := fun i => by
        by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with h' | h'; exact hne i h'
        exact hlt_ne ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h'⟩⟩
      obtain ⟨y_ord, hy_lt, hxy, hrem⟩ := equivOrd_split (h.2.1 i₁) hi₁_gt
      let y : S_mo_309311.Omega1 := ⟨y_ord, lt_trans hy_lt (b i₁).2⟩
      have hby_all : ∀ i, y.1 < (b i).1 := fun i => by
        rcases eq_or_lt_of_le (hi₁_min i (ha_all i)) with h' | h'
        · rw [h_eq h'.symm]; exact hy_lt
        · exact lt_trans hy_lt ((h.1 i₁ i).mp h')
      refine ⟨y, mk_te y (fun i => iff_of_false (not_lt.mpr (ha_all i).le) (not_lt.mpr (hby_all i).le))
        (fun i => iff_of_true (ha_all i) (hby_all i)) hxy (fun i hi => absurd hi (not_lt.mpr (ha_all i).le))
        (fun i hi => by
          rcases eq_or_lt_of_le (hi₁_min i hi) with h' | h'
          · rw [← h', h_eq h'.symm]; exact hrem
          · rw [sub_split_lt hi₁_gt h', sub_split_lt hy_lt ((h.1 i₁ i).mp h')]
            exact equivOrd_add_one_add hrem (equivOrd_succ (h.2.2 i₁ i h')))⟩
    · have ha_none : ∀ i, False := fun i => by
        rcases lt_trichotomy (a i).1 x.1 with h1 | h1 | h1
        · exact hlt_ne ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h1⟩⟩
        · exact hne i h1
        · exact hgt_ne ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, h1⟩⟩
      exact ⟨x, mk_te x (fun i => (ha_none i).elim) (fun i => (ha_none i).elim) (equivOrd_refl _ _)
        (fun i => (ha_none i).elim) (fun i => (ha_none i).elim)⟩

private def bfDepth : ∀ {α : Type} {l : ℕ}, S_mo_309311.memLang.BoundedFormula α l → ℕ
  | _, _, .falsum => 0 | _, _, .equal _ _ => 0 | _, _, .rel _ _ => 0
  | _, _, .imp f₁ f₂ => max (bfDepth f₁) (bfDepth f₂) | _, _, .all f => bfDepth f + 1

private lemma term_eq_var {α : Type} {l : ℕ} (t : S_mo_309311.memLang.Term (α ⊕ Fin l)) :
    ∃ i, t = .var i := by
  cases t with | var i => exact ⟨i, rfl⟩ | func f _ => exact Empty.elim f

private lemma realize_iff_of_tupleEquiv : ∀ {n l : ℕ}
    (φ : S_mo_309311.memLang.BoundedFormula (Fin n) l)
    {v v' : Fin n → S_mo_309311.Omega1} {xs xs' : Fin l → S_mo_309311.Omega1},
    TupleEquiv (bfDepth φ) (Sum.elim v xs) (Sum.elim v' xs') → (φ.Realize v xs ↔ φ.Realize v' xs')
  | _, _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, _, .equal t₁ t₂, v, v', xs, xs', h => by
    obtain ⟨i₁, rfl⟩ := term_eq_var t₁; obtain ⟨i₂, rfl⟩ := term_eq_var t₂
    simp only [BoundedFormula.Realize, Term.realize_var, Subtype.ext_iff]
    exact ⟨fun heq => le_antisymm (not_lt.mp fun h' => absurd ((h.1 i₂ i₁).mpr h') (not_lt.mpr heq.le))
        (not_lt.mp fun h' => absurd ((h.1 i₁ i₂).mpr h') (not_lt.mpr heq.ge)),
      fun heq => le_antisymm (not_lt.mp fun h' => absurd ((h.1 i₂ i₁).mp h') (not_lt.mpr heq.le))
        (not_lt.mp fun h' => absurd ((h.1 i₁ i₂).mp h') (not_lt.mpr heq.ge))⟩
  | _, _, .rel (l := k) r ts, v, v', xs, xs', h => by
    match k with
    | 0 | 1 | _ + 3 => exact Empty.elim r
    | 2 =>
      obtain ⟨i₀, hi₀⟩ := term_eq_var (ts 0); obtain ⟨i₁, hi₁⟩ := term_eq_var (ts 1)
      change (Structure.RelMap r fun i => (ts i).realize (Sum.elim v xs)) ↔
        Structure.RelMap r fun i => (ts i).realize (Sum.elim v' xs')
      dsimp [Structure.RelMap]; rw [hi₀, hi₁]; exact h.1 i₀ i₁
  | _, _, .imp f₁ f₂, v, v', xs, xs', h => by
    simp only [BoundedFormula.Realize]
    unfold bfDepth at h
    rw [realize_iff_of_tupleEquiv f₁ (tupleEquiv_le (le_max_left _ _) h),
      realize_iff_of_tupleEquiv f₂ (tupleEquiv_le (le_max_right _ _) h)]
  | _, _, .all f, v, v', xs, xs', h => by
    simp only [BoundedFormula.Realize]
    unfold bfDepth at h
    constructor
    · intro hall y
      obtain ⟨x, hx⟩ := tupleEquiv_step (a := Sum.elim v' xs') (b := Sum.elim v xs) (tupleEquiv_symm h) y
      change TupleEquiv (bfDepth f) (Sum.elim v' (Fin.snoc xs' y)) (Sum.elim v (Fin.snoc xs x)) at hx
      exact (realize_iff_of_tupleEquiv f (tupleEquiv_symm hx)).mp (hall x)
    · intro hall x
      obtain ⟨y, hy⟩ := tupleEquiv_step (a := Sum.elim v xs) (b := Sum.elim v' xs') h x
      change TupleEquiv (bfDepth f) (Sum.elim v (Fin.snoc xs x)) (Sum.elim v' (Fin.snoc xs' y)) at hy
      exact (realize_iff_of_tupleEquiv f hy).mpr (hall y)

end OMA.P_mo_309311

open Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_309311.main := by
  let j : OMA.S_mo_309311.Omega1 → OMA.S_mo_309311.Omega1 :=
    fun α => ⟨OMA.P_mo_309311.jOrd α.1, OMA.P_mo_309311.jOrd_lt_aleph1 α.2⟩
  refine ⟨j, ?_, ?_⟩
  · refine ⟨⟨ω ^ ω, OMA.P_mo_309311.opow_omega0_lt_aleph1⟩, fun h => ?_⟩
    have heq := congrArg Subtype.val h; change OMA.P_mo_309311.jOrd (ω ^ ω) = ω ^ ω at heq
    have hlt : ω ^ ω < ω ^ ω * (1 + 1 : Ordinal.{0}) := by
      nth_rw 1 [← mul_one (ω ^ ω : Ordinal.{0})]
      exact OMA.P_mo_309311.mul_lt_mul_l (Ordinal.opow_pos _ Ordinal.omega0_pos)
        (by rw [one_add_one_eq_two]; exact one_lt_two)
    simp only [OMA.P_mo_309311.jOrd, lt_irrefl, ↓reduceIte, Ordinal.mod_self,
      Ordinal.div_self (Ordinal.opow_pos _ Ordinal.omega0_pos).ne', add_zero] at heq
    exact hlt.ne' heq
  · intro n φ v hreal
    refine (OMA.P_mo_309311.realize_iff_of_tupleEquiv φ ⟨?_, ?_, ?_⟩).mp hreal
    · rintro (i | k) (i' | k')
      · exact OMA.P_mo_309311.jOrd_strictMono.lt_iff_lt.symm
      · exact Fin.elim0 k'
      · exact Fin.elim0 k
      · exact Fin.elim0 k
    · rintro (i | k); exact OMA.P_mo_309311.equivOrd_jOrd _ (v i).1; exact Fin.elim0 k
    · rintro (i | k) (i' | k') hij
      · exact OMA.P_mo_309311.equivOrd_jOrd_sub _ hij
      · exact Fin.elim0 k'
      · exact Fin.elim0 k
      · exact Fin.elim0 k
