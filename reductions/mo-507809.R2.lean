import OMAStatements.S_mo_507809

namespace OMA.R_mo_507809_R2

open OMA.S_mo_507809 (layer)

-- Credit: @bigdegenenergy.

/-- The bounded computation at one common layer. -/
def H1 : Prop :=
  ∀ x : ℕ, 0 < x → x ≤ 101 → Odd x → x ∈ layer 23

/-- Above the bound, there is a backward path through positive odd integers
ending strictly below the starting value. Intermediate values need not decrease. -/
def H2 : Prop :=
  ∀ y : {x : ℕ // 0 < x ∧ Odd x}, 101 < y.val →
    ∃ z : {x : ℕ // 0 < x ∧ Odd x}, z.val < y.val ∧
      Relation.ReflTransGen
        (fun a b => (3 * b.val + 1).divMaxPow 2 = a.val ∨
                    (3 * b.val + 3).divMaxPow 2 = a.val) y z

theorem step_mem {n x y : ℕ} (hx : x ∈ layer n)
    (h : (3 * x + 1).divMaxPow 2 = y ∨ (3 * x + 3).divMaxPow 2 = y) :
    y ∈ layer (n + 1) := by
  rw [layer, Finset.mem_union]
  rcases h with h | h
  · exact Or.inl (Finset.mem_image.mpr ⟨x, hx, h⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨x, hx, h⟩)

theorem fold_mem {f : ℕ → ℕ → Option ℕ}
    (hf : ∀ a b q, f a b = some q →
      (3 * a + 1).divMaxPow 2 = q ∨ (3 * a + 3).divMaxPow 2 = q)
    (bs : List ℕ) {n x y : ℕ} (hx : x ∈ layer n)
    (h : bs.foldlM f x = some y) : y ∈ layer (n + bs.length) := by
  induction bs generalizing n x with
  | nil =>
    change some x = some y at h
    obtain rfl := Option.some.inj h
    simpa only [List.length_nil, Nat.add_zero] using hx
  | cons b bs ih =>
    cases hstep : f x b with
    | none => simp [List.foldlM_cons, hstep] at h
    | some q =>
      have hs : bs.foldlM f q = some y := by simpa [List.foldlM_cons, hstep] using h
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 bs.length] using
        ih (step_mem hx (hf x b q hstep)) hs

theorem divMaxPow_of_odd_factor {m e q : ℕ} (h : 2 ^ e * q = m) (hq : q % 2 = 1) :
    m.divMaxPow 2 = q := by
  have hqn : q ≠ 0 := by omega
  have hm : m ≠ 0 := h ▸ Nat.mul_ne_zero (pow_ne_zero _ (by decide)) hqn
  have hd : ¬ 2 ∣ q := by simp [Nat.dvd_iff_mod_eq_zero, hq]
  exact congrArg Prod.snd (Nat.maxPowDvdDiv_of_pow_mul_eq hm h hd)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- A path certificate for every odd number up to 101. Each five-bit digit,
read from least to most significant, encodes a branch in its low bit and
an exponent of two in its four high bits. -/
theorem verified_walks : ∃ f : ℕ → ℕ → Option ℕ,
    (∀ a b q, f a b = some q →
      (3 * a + 1).divMaxPow 2 = q ∨ (3 * a + 3).divMaxPow 2 = q) ∧
    ∀ k : Fin 51, ∃ bs : List ℕ, bs.length = 23 ∧ bs.foldlM f 1 = some (2 * k.val + 1) := by
  let codes : List ℕ :=
    [0x10842108421084210842108421084, 0xc842108421084210842108421084, 0x8642108421084210842108421084,
     0x10621908421084210842108421084, 0xc432108421084210842108421084, 0x88310c8421084210842108421084,
     0x104220c4321084210842108421084, 0xc621908421084210842108421084, 0x8441886421084210842108421084,
     0x10831904220c43210842108421084, 0xc821106219084210842108421084, 0x86310c8421084210842108421084,
     0x10632084418864210842108421084, 0xc4220c4321084210842108421084, 0x88418c8211062190842108421084,
     0x10431088310c84210842108421084, 0xc641088310c84210842108421084, 0x8431886421084210842108421084,
     0x1086110622084320c641088310c84, 0xc831904220c43210842108421084, 0x8621106219084210842108421084,
     0x208210c4219063208441886421084, 0xc4420c641088310c842108421084, 0x8821884418864210842108421084,
     0x10c220c441086418c821106219084, 0xc632084418864210842108421084, 0x84218c4321084210842108421084,
     0x110220c8210c42190632084418864, 0x1c8320c6218c641088310c8421084, 0x86418c8211062190842108421084,
     0x10621086310c84210842108421084, 0xc431088310c84210842108421084, 0x18441888210c831904220c4321084,
     0x10421906320844188642108421084, 0xc622106320844188642108421084, 0x84410c4220c43210842108421084,
     0x2044190421884320c641088310c84, 0x2c8320c4218863108431886421084, 0x8631904220c43210842108421084,
     0x10a410c621086310c842108421084, 0xc4210c6219084210842108421084, 0x1847208431888210c831904220c43,
     0x10c410c6310c63208441886421084, 0x14831104219063208441886421084, 0x84320c641088310c842108421084,
     0x10821084410c4220c432108421084, 0xc831084318864210842108421084, 0x8621884418864210842108421084,
     0x2082188431086418c821106219084, 0xcc220c441086418c821106219084, 0x88210c831904220c432108421084]
  let path (k : Fin 51) :=
    (List.range 23).map (fun i => (codes[k.val]?.getD 0) / 32 ^ i % 32)
  let f (a b : ℕ) : Option ℕ :=
    let m := 3 * a + (if b % 2 = 0 then 1 else 3)
    let p := 2 ^ (b / 2)
    let q := m / p
    if p * q = m ∧ q % 2 = 1 then some q else none
  have hf : ∀ a b q, f a b = some q →
      (3 * a + 1).divMaxPow 2 = q ∨ (3 * a + 3).divMaxPow 2 = q := by
    intro a b q h
    let m := 3 * a + (if b % 2 = 0 then 1 else 3)
    let p := 2 ^ (b / 2)
    let v := m / p
    change (if p * v = m ∧ v % 2 = 1 then some v else none) = some q at h
    by_cases hv : p * v = m ∧ v % 2 = 1
    · rw [if_pos hv] at h
      have hval : m.divMaxPow 2 = q :=
        (divMaxPow_of_odd_factor hv.1 hv.2).trans (Option.some.inj h)
      by_cases hb : b % 2 = 0
      · exact Or.inl (by simpa only [m, if_pos hb] using hval)
      · exact Or.inr (by simpa only [m, if_neg hb] using hval)
    · rw [if_neg hv] at h
      cases h
  have check : ∀ k : Fin 51, (path k).foldlM f 1 = some (2 * k.val + 1) := by
    dsimp only [path, codes, f]
    decide +kernel
  exact ⟨f, hf, fun k => ⟨path k, by simp only [path, List.length_map, List.length_range], check k⟩⟩

theorem checked_base : H1 := by
  obtain ⟨f, hf, hpaths⟩ := verified_walks
  intro x _ hx ho
  obtain ⟨k, rfl⟩ := ho.exists_bit1
  let i : Fin 51 := ⟨k, by omega⟩
  obtain ⟨bs, hlen, hwalk⟩ := hpaths i
  have hstart : 1 ∈ layer 0 := by simp only [layer, Finset.mem_singleton]
  have hi : 0 + bs.length = 23 := by rw [Nat.zero_add, hlen]
  exact (congrArg (fun n => 2 * k + 1 ∈ layer n) hi).mp (fold_mem hf bs hstart hwalk)

theorem layer_odd {n x : ℕ} (hx : x ∈ layer n) : Odd x := by
  cases n with
  | zero => simpa [layer] using (show x = 1 from by simpa [layer] using hx) ▸ (by decide : Odd (1 : ℕ))
  | succ n =>
    rw [layer, Finset.mem_union] at hx
    have oddpart (m : ℕ) (hm : m ≠ 0) : Odd (m.divMaxPow 2) := by
      apply Nat.not_even_iff_odd.mp
      rw [even_iff_two_dvd]
      exact Nat.not_dvd_divMaxPow (by decide) hm
    rcases hx with hx | hx
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact oddpart _ (by omega)
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact oddpart _ (by omega)

theorem lift_backward_path {y z : {x : ℕ // 0 < x ∧ Odd x}}
    (h : Relation.ReflTransGen
        (fun a b => (3 * b.val + 1).divMaxPow 2 = a.val ∨
                    (3 * b.val + 3).divMaxPow 2 = a.val) y z)
    (hz : ∃ n, z.val ∈ layer n) : ∃ n, y.val ∈ layer n := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hz
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, step_mem hn hab⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_507809.main := by
  intro h1 h2
  ext x
  simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, hn⟩
    have ho := layer_odd hn
    exact ⟨ho.pos, ho⟩
  · induction x using Nat.strong_induction_on with
    | h x ih =>
      rintro ⟨hx, ho⟩
      by_cases hsmall : x ≤ 101
      · exact ⟨23, h1 x hx hsmall ho⟩
      · obtain ⟨z, hzlt, hpath⟩ := h2 ⟨x, hx, ho⟩ (Nat.lt_of_not_ge hsmall)
        exact lift_backward_path hpath (ih z.val hzlt z.property)

end OMA.R_mo_507809_R2
