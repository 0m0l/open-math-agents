import OMAReductions.R_oeis_a254639_R1_H2_R1

-- Credit: @vavo

-- Counting lemmas adapted from proofs/oeis-a254639.R1.H1.lean by @mjsechrest2.
-- The new case uses a single independently enumerated witness and fresh bounds.
namespace OMA.P_oeis_a254639_R1_H1_H2_case101

def tx (x : ℕ) : ℕ := x * (x + 1) / 2
def ty (y : ℕ) : ℕ := y * (3 * y + 2)
def tz (z : ℕ) : ℕ := z * (3 * z - 2)

def countZX (m vy : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, z, x, acc =>
    let vz := vy + tz z
    if m < vz then acc
    else
      let s := vz + tx x
      if s == m then countZX m vy fuel (z + 1) x (acc + 1)
      else if s < m then countZX m vy fuel (z + 1) x acc
      else if x == 0 then countZX m vy fuel (z + 1) 0 acc
      else countZX m vy fuel z (x - 1) acc

def countY (m X Z : ℕ) : ℕ → ℕ
  | 0 => 0
  | y + 1 =>
    let vy := ty y
    (if vy ≤ m then countZX m vy (X + Z + 2) 0 X 0 else 0) + countY m X Z y

private lemma tx_strictMono : StrictMono tx := by
  intro a b hab
  dsimp [tx]
  have h1 : 2 ∣ a * (a + 1) := Nat.even_mul_succ_self a |>.two_dvd
  have h2 : 2 ∣ b * (b + 1) := Nat.even_mul_succ_self b |>.two_dvd
  have hlt : a * (a + 1) < b * (b + 1) := by nlinarith
  omega

private lemma ty_strictMono : StrictMono ty := by
  intro a b hab
  dsimp [ty]
  nlinarith

private lemma tz_strictMono : StrictMono tz := by
  intro a b hab
  dsimp [tz]
  rcases a with _ | a
  · rcases b with _ | b
    · omega
    · simp; nlinarith
  · have hb : 1 ≤ b := by omega
    nlinarith [Nat.sub_add_cancel (show 2 ≤ 3 * (a + 1) by omega),
      Nat.sub_add_cancel (show 2 ≤ 3 * b by omega)]

private lemma countZX_eq (m vy X Z : ℕ) (htzZ : m < tz Z) :
    ∀ fuel z x acc,
      (Z - z) + x ≤ fuel →
      x ≤ X →
      (∀ z', z ≤ z' → ∀ x', x < x' → m < vy + tz z' + tx x') →
      countZX m vy fuel z x acc =
        acc + ((Finset.range (X + 1) ×ˢ Finset.Ico z Z).filter
          fun p => tx p.1 + vy + tz p.2 = m).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro z x acc hfuel _ _
    have hz : Z ≤ z := by omega
    have hIco : Finset.Ico z Z = ∅ := Finset.Ico_eq_empty_of_le hz
    simp [countZX, hIco]
  | succ fuel ih =>
    intro z x acc hfuel hxX hinv
    simp only [countZX]
    split_ifs with hvz hs_eq hs_lt hx0
    · have hempty : ((Finset.range (X + 1) ×ˢ Finset.Ico z Z).filter
          fun p => tx p.1 + vy + tz p.2 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨x', z'⟩ hp
        simp only [Finset.mem_product, Finset.mem_Ico] at hp ⊢
        have := tz_strictMono.monotone hp.2.1
        omega
      rw [hempty, Finset.card_empty, add_zero]
    · have hzZ : z < Z := by
        by_contra hge
        have : tz Z ≤ tz z := tz_strictMono.monotone (by omega)
        omega
      have hs : vy + tz z + tx x = m := by simpa using hs_eq
      rw [ih (z + 1) x (acc + 1) (by omega) hxX (fun z' hz' => hinv z' (by omega))]
      have hsplit : (Finset.range (X + 1) ×ˢ Finset.Ico z Z) =
          (Finset.range (X + 1) ×ˢ {z}) ∪ (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
          Finset.mem_range]
        constructor <;> intro h <;> omega
      have hdisj : Disjoint (Finset.range (X + 1) ×ˢ {z})
          (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hslice : ((Finset.range (X + 1) ×ˢ {z}).filter
          fun p => tx p.1 + vy + tz p.2 = m) = {(x, z)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, rfl⟩, heq⟩
          refine ⟨?_, rfl⟩
          have : tx a = tx x := by omega
          exact tx_strictMono.injective this
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨by omega, rfl⟩, by omega⟩
      rw [hslice, Finset.card_singleton]
      omega
    · have hzZ : z < Z := by
        by_contra hge
        have : tz Z ≤ tz z := tz_strictMono.monotone (by omega)
        omega
      rw [ih (z + 1) x acc (by omega) hxX (fun z' hz' => hinv z' (by omega))]
      have hsplit : (Finset.range (X + 1) ×ˢ Finset.Ico z Z) =
          (Finset.range (X + 1) ×ˢ {z}) ∪ (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
          Finset.mem_range]
        constructor <;> intro h <;> omega
      have hdisj : Disjoint (Finset.range (X + 1) ×ˢ {z})
          (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hslice : ((Finset.range (X + 1) ×ˢ {z}).filter
          fun p => tx p.1 + vy + tz p.2 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨a, b⟩ hp
        simp only [Finset.mem_product, Finset.mem_singleton] at hp ⊢
        obtain ⟨_, hb⟩ := hp
        rw [hb]
        rcases le_or_gt a x with hle | hgt
        · have := tx_strictMono.monotone hle
          omega
        · have := hinv z (le_refl z) a hgt
          omega
      rw [hslice, Finset.card_empty, zero_add]
    · have hzZ : z < Z := by
        by_contra hge
        have : tz Z ≤ tz z := tz_strictMono.monotone (by omega)
        omega
      have hx_eq : x = 0 := by simpa using hx0
      subst hx_eq
      have hgt : m < vy + tz z + tx 0 := by
        have hne : vy + tz z + tx 0 ≠ m := by simpa using hs_eq
        omega
      rw [ih (z + 1) 0 acc (by omega) hxX (fun z' hz' => hinv z' (by omega))]
      have hsplit : (Finset.range (X + 1) ×ˢ Finset.Ico z Z) =
          (Finset.range (X + 1) ×ˢ {z}) ∪ (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton,
          Finset.mem_range]
        constructor <;> intro h <;> omega
      have hdisj : Disjoint (Finset.range (X + 1) ×ˢ {z})
          (Finset.range (X + 1) ×ˢ Finset.Ico (z + 1) Z) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico] at h1 h2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      have hslice : ((Finset.range (X + 1) ×ˢ {z}).filter
          fun p => tx p.1 + vy + tz p.2 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨a, b⟩ hp
        simp only [Finset.mem_product, Finset.mem_singleton] at hp ⊢
        obtain ⟨_, hb⟩ := hp
        rw [hb]
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · omega
        · have := hinv z (le_refl z) a hpos
          omega
      rw [hslice, Finset.card_empty, zero_add]
    · have hx_pos : 0 < x := by
        have hne : x ≠ 0 := by simpa using hx0
        omega
      have hgt : m < vy + tz z + tx x := by
        have hne : vy + tz z + tx x ≠ m := by simpa using hs_eq
        omega
      apply ih z (x - 1) acc (by omega) (by omega)
      intro z' hz' x' hx'
      rcases lt_or_eq_of_le (show x ≤ x' by omega) with hlt | rfl
      · exact hinv z' hz' x' hlt
      · have := tz_strictMono.monotone hz'
        omega

private lemma countY_eq_r (m X Y Z : ℕ)
    (htx : m < tx (X + 1)) (hty : m < ty Y) (htz : m < tz Z) :
    countY m X Z Y = OMA.S_oeis_a254639.r m := by
  have hY : ∀ y ≤ Y,
      countY m X Z y =
        ((Finset.range (X + 1) ×ˢ Finset.range y ×ˢ Finset.range Z).filter
          fun p => tx p.1 + ty p.2.1 + tz p.2.2 = m).card := by
    intro y
    induction y with
    | zero => intro _; simp [countY]
    | succ y ih =>
      intro hy
      simp only [countY]
      rw [ih (by omega)]
      have hsplit : (Finset.range (X + 1) ×ˢ Finset.range (y + 1) ×ˢ Finset.range Z) =
          (Finset.range (X + 1) ×ˢ {y} ×ˢ Finset.range Z) ∪
          (Finset.range (X + 1) ×ˢ Finset.range y ×ˢ Finset.range Z) := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_product, Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.range (X + 1) ×ˢ {y} ×ˢ Finset.range Z)
          (Finset.range (X + 1) ×ˢ Finset.range y ×ˢ Finset.range Z) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b, c⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at h1 h2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      congr 1
      have hrow : ((Finset.range (X + 1) ×ˢ {y} ×ˢ Finset.range Z).filter
          fun p => tx p.1 + ty p.2.1 + tz p.2.2 = m).card =
          ((Finset.range (X + 1) ×ˢ Finset.Ico 0 Z).filter
            fun p => tx p.1 + ty y + tz p.2 = m).card := by
        apply Finset.card_bij (fun p _ => (p.1, p.2.2))
        · intro ⟨a, b, c⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_singleton, Finset.mem_Ico] at hp ⊢
          rcases hp with ⟨⟨ha, rfl, hc⟩, heq⟩
          exact ⟨⟨ha, by omega, hc⟩, heq⟩
        · intro ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rw [h1.1.2.1, h2.1.2.1]
        · intro ⟨a, c⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
            Finset.mem_Ico] at hp
          exact ⟨(a, y, c), by simp [hp.1.1, hp.1.2.2, hp.2], rfl⟩
      rw [hrow]
      split_ifs with hvy
      · rw [countZX_eq m (ty y) X Z htz (X + Z + 2) 0 X 0 (by omega) (le_refl X)]
        · omega
        · intro z' _ x' hx'
          have : tx (X + 1) ≤ tx x' := tx_strictMono.monotone (by omega)
          omega
      · have hempty : ((Finset.range (X + 1) ×ˢ Finset.Ico 0 Z).filter
            fun p => tx p.1 + ty y + tz p.2 = m) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ⟨a, c⟩ _
          omega
        rw [hempty, Finset.card_empty]
  rw [hY Y (le_refl Y)]
  unfold OMA.S_oeis_a254639.r
  apply congrArg Finset.card
  apply Finset.ext
  rintro ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  dsimp only [tx, ty, tz]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, heq⟩
    have hx_le : x ≤ m := by
      rcases x with _ | x
      · omega
      · have : 2 * (x + 1) ≤ (x + 1) * (x + 1 + 1) := by nlinarith
        omega
    have hy_le : y ≤ m := by
      have : y ≤ y * (3 * y + 2) := by nlinarith
      omega
    have hz_le : z ≤ m := by
      rcases z with _ | z
      · omega
      · have h1 : 3 * (z + 1) - 2 = 3 * z + 1 := by omega
        have h2 : z + 1 ≤ (z + 1) * (3 * (z + 1) - 2) := by rw [h1]; nlinarith
        omega
    exact ⟨⟨by omega, by omega, by omega⟩, heq⟩
  · rintro ⟨⟨_, _, _⟩, heq⟩
    have hx_lt : x < X + 1 := by
      by_contra hge
      have : tx (X + 1) ≤ tx x := tx_strictMono.monotone (by omega)
      dsimp [tx] at this htx
      omega
    have hy_lt : y < Y := by
      by_contra hge
      have : ty Y ≤ ty y := ty_strictMono.monotone (by omega)
      dsimp [ty] at this hty
      omega
    have hz_lt : z < Z := by
      by_contra hge
      have : tz Z ≤ tz z := tz_strictMono.monotone (by omega)
      dsimp [tz] at this htz
      omega
    exact ⟨⟨hx_lt, hy_lt, hz_lt⟩, heq⟩


end OMA.P_oeis_a254639_R1_H1_H2_case101

open OMA.P_oeis_a254639_R1_H1_H2_case101

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a254639_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst n
  refine ⟨17572, by decide, ?_⟩
  rw [← countY_eq_r 17572 186 77 77 (by decide) (by decide) (by decide)]
  rfl
