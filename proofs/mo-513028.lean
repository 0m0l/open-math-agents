import OMAStatements.S_mo_513028
import Mathlib
-- Credit: @pankajarm

namespace OMA.X513

open OMA.S_mo_513028

section P3

variable {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C n →+ C (n + 1)}
  {F : ℕ → ∀ n, AddSubgroup (C n)}

theorem filt_anti (hF : IsFilteredComplex C d F) {a b : ℕ} (h : b ≤ a) (n : ℕ) :
    F a n ≤ F b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (hF.2.1 (b + k) n) (ih (by omega))

theorem filt_bot (hF : IsFilteredComplex C d F) (hfin : IsFiniteFiltration C F) {k n : ℕ}
    (h : n + 1 ≤ k) (x : C n) (hx : x ∈ F k n) : x = 0 := by
  have := filt_anti hF h n hx
  rw [hfin n] at this
  exact this

theorem bound_succ_iff (hF : IsFilteredComplex C d F) (r p m : ℕ) (x : C (m + 1)) :
    IsSSBound C d F r p (m + 1) x ↔
      ∃ y : C m, y ∈ F (p + 1 - r) m ∧ x - d m y ∈ F (p + 1) (m + 1) := by
  simp only [IsSSBound]
  split_ifs with hr
  · subst hr
    constructor
    · intro hx; exact ⟨0, zero_mem _, by simpa using hx⟩
    · rintro ⟨y, hy, hxy⟩
      have := add_mem hxy (hF.2.2 _ _ y hy)
      simpa using this
  · exact Iff.rfl

theorem dbound (hF : IsFilteredComplex C d F) (hC : IsCochainComplex C d) (r p n : ℕ) (x : C n)
    (hx : IsSSBound C d F r p n x) : ∃ z ∈ F (p + 1) n, d n x = d n z := by
  cases n with
  | zero => exact ⟨x, hx, rfl⟩
  | succ m =>
    obtain ⟨y, -, hxy⟩ := (bound_succ_iff hF r p m x).1 hx
    refine ⟨_, hxy, ?_⟩
    rw [map_sub, hC m y, sub_zero]

theorem cycle_mono (hF : IsFilteredComplex C d F) {r p n : ℕ} {x : C n}
    (h : IsSSCycle C d F (r + 1) p n x) : IsSSCycle C d F r p n x :=
  ⟨h.1, filt_anti hF (by omega) _ h.2⟩

end P3

section P3b

variable {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C n →+ C (n + 1)}
  {F : ℕ → ∀ n, AddSubgroup (C n)}
  {C' : ℕ → Type} [∀ n, AddCommGroup (C' n)] {d' : ∀ n, C' n →+ C' (n + 1)}
  {G : ℕ → ∀ n, AddSubgroup (C' n)} {φ : ∀ n, C n →+ C' n}

theorem iso_step (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ) (hφF : IsFilteredMap C F C' G φ) (r : ℕ)
    (hiso : ∀ p n, IsSSIsoAt C d F C' d' G φ r p n) (p n : ℕ) :
    IsSSIsoAt C d F C' d' G φ (r + 1) p n := by
  constructor
  · -- injectivity
    intro x hx hb'
    cases n with
    | zero => exact (hiso p 0).1 x (cycle_mono hF hx) hb'
    | succ m =>
      by_cases hpr : p < r
      · have e1 : p + 1 - r = 0 := by omega
        have e2 : p + 1 - (r + 1) = 0 := by omega
        have hb'' : IsSSBound C' d' G r p (m + 1) (φ (m + 1) x) := by
          rw [bound_succ_iff hG, e1]; rw [bound_succ_iff hG, e2] at hb'; exact hb'
        have := (hiso p (m + 1)).1 x (cycle_mono hF hx) hb''
        rw [bound_succ_iff hF, e1] at this
        rw [bound_succ_iff hF, e2]; exact this
      · push Not at hpr
        obtain ⟨y', hy'G, hxy'⟩ := (bound_succ_iff hG _ _ _ _).1 hb'
        have e3 : p + 1 - (r + 1) = p - r := by omega
        rw [e3] at hy'G
        have hφx : φ (m + 1) x ∈ G p (m + 1) := hφF _ _ x hx.1
        have hdy' : d' m y' ∈ G (p - r + r) (m + 1) := by
          rw [Nat.sub_add_cancel hpr]
          have := sub_mem hφx (hG.2.1 p _ hxy')
          simpa using this
        obtain ⟨y, hy, hby⟩ := (hiso (p - r) m).2 y' ⟨hy'G, hdy'⟩
        obtain ⟨z'', hz'', hdz⟩ := dbound hG hC' _ _ _ _ hby
        have hcyc : IsSSCycle C d F r p (m + 1) (x - d m y) := by
          refine ⟨sub_mem hx.1 ?_, ?_⟩
          · have := hy.2; rwa [Nat.sub_add_cancel hpr] at this
          · rw [map_sub, hC m y, sub_zero]
            exact filt_anti hF (by omega) _ hx.2
        have hbφ : IsSSBound C' d' G r p (m + 1) (φ (m + 1) (x - d m y)) := by
          rw [bound_succ_iff hG]
          refine ⟨z'', by rwa [show p + 1 - r = p - r + 1 by omega], ?_⟩
          rw [← hdz, map_sub, hφ, map_sub]
          convert hxy' using 1
          abel
        obtain ⟨w, hw, hxw⟩ := (bound_succ_iff hF _ _ _ _).1 ((hiso p (m + 1)).1 _ hcyc hbφ)
        rw [bound_succ_iff hF, e3]
        refine ⟨y + w, add_mem hy.1 (filt_anti hF (by omega) _ hw), ?_⟩
        convert hxw using 1
        rw [map_add]; abel
  · -- surjectivity
    intro x' hx'
    obtain ⟨x, hx, hbx⟩ := (hiso p n).2 x' (cycle_mono hG hx')
    obtain ⟨z', hz', hdz'⟩ := dbound hG hC' _ _ _ _ hbx
    have hdcyc : IsSSCycle C d F r (p + r) (n + 1) (d n x) := by
      refine ⟨hx.2, ?_⟩
      rw [hC n x]; exact zero_mem _
    have hdb : IsSSBound C' d' G r (p + r) (n + 1) (φ (n + 1) (d n x)) := by
      rw [bound_succ_iff hG]
      refine ⟨-z', ?_, ?_⟩
      · rw [show p + r + 1 - r = p + 1 by omega]; exact neg_mem hz'
      · rw [hφ, map_neg, sub_neg_eq_add, ← hdz', map_sub, add_sub_cancel]
        have := hx'.2
        rwa [show p + (r + 1) = p + r + 1 by omega] at this
    obtain ⟨y, hy, hxy⟩ := (bound_succ_iff hF _ _ _ _).1 ((hiso (p + r) (n + 1)).1 _ hdcyc hdb)
    rw [show p + r + 1 - r = p + 1 by omega] at hy
    refine ⟨x - y, ⟨sub_mem hx.1 (hF.2.1 p n hy), ?_⟩, ?_⟩
    · rw [map_sub, show p + (r + 1) = p + r + 1 by omega]; exact hxy
    · have hφy : φ n y ∈ G (p + 1) n := hφF _ _ y hy
      cases n with
      | zero =>
        show x' - φ 0 (x - y) ∈ G (p + 1) 0
        have : x' - φ 0 (x - y) = (x' - φ 0 x) + φ 0 y := by rw [map_sub]; abel
        rw [this]; exact add_mem hbx hφy
      | succ m =>
        obtain ⟨w', hw', hxw'⟩ := (bound_succ_iff hG _ _ _ _).1 hbx
        rw [bound_succ_iff hG]
        refine ⟨w', filt_anti hG (by omega) _ hw', ?_⟩
        have : x' - φ (m + 1) (x - y) - d' m w' = (x' - φ (m + 1) x - d' m w') + φ (m + 1) y := by
          rw [map_sub]; abel
        rw [this]; exact add_mem hxw' hφy

theorem part3 (hC : IsCochainComplex C d) (hC' : IsCochainComplex C' d')
    (hF : IsFilteredComplex C d F) (hG : IsFilteredComplex C' d' G)
    (hφ : IsCochainMap C d C' d' φ) (hφF : IsFilteredMap C F C' G φ) :
    (∀ r, (∀ p n, IsSSIsoAt C d F C' d' G φ r p n) →
        ∀ s, r ≤ s → ∀ p n, IsSSIsoAt C d F C' d' G φ s p n) ∧
    (IsFiniteFiltration C F → IsFiniteFiltration C' G →
        (∀ p n, IsSSIsoAt C d F C' d' G φ 2 p n) →
        ∀ n, IsCohomIsoAt C d C' d' φ n) := by
  have h3a : ∀ r, (∀ p n, IsSSIsoAt C d F C' d' G φ r p n) →
      ∀ s, r ≤ s → ∀ p n, IsSSIsoAt C d F C' d' G φ s p n := by
    intro r hr s hs
    induction s, hs using Nat.le_induction with
    | base => exact hr
    | succ s _ ih => exact iso_step hC hC' hF hG hφ hφF s ih
  refine ⟨h3a, ?_⟩
  intro hfin hfin' h2 n
  have hall : ∀ s, 2 ≤ s → ∀ p n, IsSSIsoAt C d F C' d' G φ s p n := h3a 2 h2
  constructor
  · -- injectivity, descending induction on the filtration
    have key : ∀ k p, n + 1 ≤ p + k → ∀ x : C n, x ∈ F p n → d n x = 0 →
        IsCoboundaryAt C' d' n (φ n x) → IsCoboundaryAt C d n x := by
      intro k
      induction k with
      | zero =>
        intro p hp x hx _ _
        have := filt_bot hF hfin (by omega) x hx
        subst this
        cases n with
        | zero => rfl
        | succ m => exact ⟨0, map_zero _⟩
      | succ k ih =>
        intro p hp x hx hdx hcob
        set r := p + 2 + n
        have hiso := hall r (by omega) p n
        have hcyc : IsSSCycle C d F r p n x := ⟨hx, by rw [hdx]; exact zero_mem _⟩
        cases n with
        | zero =>
          have hb : IsSSBound C' d' G r p 0 (φ 0 x) := by
            show φ 0 x ∈ G (p + 1) 0
            have : φ 0 x = 0 := hcob
            rw [this]; exact zero_mem _
          have hx1 : x ∈ F (p + 1) 0 := hiso.1 x hcyc hb
          exact ih (p + 1) (by omega) x hx1 hdx hcob
        | succ m =>
          obtain ⟨y', hy'⟩ := hcob
          have hb : IsSSBound C' d' G r p (m + 1) (φ (m + 1) x) := by
            rw [bound_succ_iff hG]
            refine ⟨y', ?_, ?_⟩
            · rw [show p + 1 - r = 0 by omega, hG.1]; trivial
            · rw [hy', sub_self]; exact zero_mem _
          obtain ⟨w, -, hxw⟩ := (bound_succ_iff hF _ _ _ _).1 (hiso.1 x hcyc hb)
          have hz := ih (p + 1) (by omega) (x - d m w) hxw
            (by rw [map_sub, hdx, hC m w, sub_zero])
            ⟨y' - φ m w, by rw [map_sub, map_sub, hy', hφ]⟩
          obtain ⟨u, hu⟩ := hz
          exact ⟨u + w, by rw [map_add, hu, sub_add_cancel]⟩
    intro x hdx hcob
    exact key (n + 1) 0 (by omega) x (by rw [hF.1]; trivial) hdx hcob
  · have key : ∀ k p, n + 1 ≤ p + k → ∀ x' : C' n, x' ∈ G p n → d' n x' = 0 →
        ∃ x : C n, d n x = 0 ∧ IsCoboundaryAt C' d' n (x' - φ n x) := by
      intro k
      induction k with
      | zero =>
        intro p hp x' hx' _
        have := filt_bot hG hfin' (by omega) x' hx'
        subst this
        refine ⟨0, map_zero _, ?_⟩
        cases n with
        | zero => show (0 : C' 0) - φ 0 0 = 0; simp
        | succ m => exact ⟨0, by simp⟩
      | succ k ih =>
        intro p hp x' hx' hdx'
        set r := p + 2 + n
        have hiso := hall r (by omega) p n
        obtain ⟨x, hx, hbx⟩ := hiso.2 x' ⟨hx', by rw [hdx']; exact zero_mem _⟩
        have hdx : d n x = 0 := filt_bot hF hfin (by omega) _ hx.2
        cases n with
        | zero =>
          have hz : x' - φ 0 x ∈ G (p + 1) 0 := hbx
          obtain ⟨x₂, hx₂, hc⟩ := ih (p + 1) (by omega) _ hz
            (by rw [map_sub, hdx', ← hφ, hdx, map_zero, sub_zero])
          refine ⟨x + x₂, by rw [map_add, hdx, hx₂, add_zero], ?_⟩
          have hc' : x' - φ 0 x - φ 0 x₂ = 0 := hc
          show x' - φ 0 (x + x₂) = 0
          rw [map_add, ← hc']; abel
        | succ m =>
          obtain ⟨w', -, hxw'⟩ := (bound_succ_iff hG _ _ _ _).1 hbx
          obtain ⟨x₂, hx₂, v', hv'⟩ := ih (p + 1) (by omega) _ hxw'
            (by rw [map_sub, map_sub, hdx', ← hφ, hdx, map_zero, hC' m w', sub_zero, sub_zero])
          refine ⟨x + x₂, by rw [map_add, hdx, hx₂, add_zero], v' + w', ?_⟩
          rw [map_add, hv', map_add]; abel
    intro x' hdx'
    exact key (n + 1) 0 (by omega) x' (by rw [hG.1]; trivial) hdx'

end P3b

end OMA.X513
namespace OMA.X513

open OMA.S_mo_513028

section P1

variable {A : ℕ → ℕ → Type} [∀ a b, AddCommGroup (A a b)]
  {dh : ∀ a b, A a b →+ A (a + 1) b} {dv : ∀ a b, A a b →+ A a (b + 1)}

theorem altSign_eq {G : Type} [AddCommGroup G] (a : ℕ) (x : G) :
    altSign a x = ((-1 : ℤ) ^ a) • x := by
  unfold altSign
  rcases Nat.even_or_odd a with h | h
  · rw [if_pos (Nat.even_iff.1 h), h.neg_one_pow, one_smul]
  · rw [if_neg (by rw [Nat.odd_iff.1 h]; omega), h.neg_one_pow, neg_one_smul]

theorem altSign_succ {G : Type} [AddCommGroup G] (a : ℕ) (x : G) :
    altSign (a + 1) x = -altSign a x := by
  rw [altSign_eq, altSign_eq, pow_succ, mul_neg_one, neg_smul]

theorem altSign_map {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (a : ℕ)
    (x : G) : f (altSign a x) = altSign a (f x) := by
  rw [altSign_eq, altSign_eq, map_zsmul]

theorem altSign_altSign {G : Type} [AddCommGroup G] (a : ℕ) (x : G) :
    altSign a (altSign a x) = x := by
  rw [altSign_eq, altSign_eq, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

theorem altSign_eq_zero {G : Type} [AddCommGroup G] (a : ℕ) (x : G) :
    altSign a x = 0 ↔ x = 0 := by
  unfold altSign; split_ifs <;> simp

theorem altSign_zero' {G : Type} [AddCommGroup G] (a : ℕ) : altSign a (0 : G) = 0 := by
  rw [altSign_eq_zero]

theorem dTot_ev (n a b : ℕ) (h : a + b = n + 1) (x : Tot A n) :
    dTot A dh dv n x ⟨(a, b), h⟩ = dHorizAt A dh n x a b h + dVertAt A dv n x a b h := rfl

theorem dH_zero (n b : ℕ) (h : 0 + b = n + 1) (x : Tot A n) :
    dHorizAt A dh n x 0 b h = 0 := rfl

theorem dH_succ (n a b : ℕ) (h : a + 1 + b = n + 1) (x : Tot A n) :
    dHorizAt A dh n x (a + 1) b h = dh a b (x ⟨(a, b), by simp only; omega⟩) := rfl

theorem dV_zero (n a : ℕ) (h : a + 0 = n + 1) (x : Tot A n) :
    dVertAt A dv n x a 0 h = 0 := by
  cases a <;> rfl

theorem dV_succ (n a b : ℕ) (h : a + (b + 1) = n + 1) (x : Tot A n) :
    dVertAt A dv n x a (b + 1) h = altSign a (dv a b (x ⟨(a, b), by simp only; omega⟩)) := by
  cases a <;> rfl

theorem mem_kf (p n : ℕ) (x : Tot A n) :
    x ∈ koszulFilt A p n ↔ ∀ ab : { ab : ℕ × ℕ // ab.1 + ab.2 = n }, ab.1.1 < p → x ab = 0 :=
  Iff.rfl

theorem kf_low {p n : ℕ} {x : Tot A n} (hx : x ∈ koszulFilt A p n) (a b : ℕ) (h : a + b = n)
    (ha : a < p) : x ⟨(a, b), h⟩ = 0 := hx ⟨(a, b), h⟩ ha

theorem dTot_filt (p n : ℕ) (x : Tot A n) (hx : x ∈ koszulFilt A p n) :
    dTot A dh dv n x ∈ koszulFilt A p (n + 1) := by
  rintro ⟨⟨a, b⟩, h⟩ (ha : a < p)
  rw [dTot_ev]
  rcases a with _ | a <;> rcases b with _ | b
  · simp at h
  · rw [dH_zero, dV_succ, kf_low hx _ _ _ ha, map_zero, altSign_zero', add_zero]
  · rw [dH_succ, dV_zero, kf_low hx _ _ _ (by omega), map_zero, add_zero]
  · rw [dH_succ, dV_succ, kf_low hx _ _ _ (by omega), kf_low hx _ _ _ ha, map_zero, map_zero,
      altSign_zero', add_zero]

theorem dTot_sq (hdh : ∀ a b (x : A a b), dh (a + 1) b (dh a b x) = 0)
    (hdv : ∀ a b (x : A a b), dv a (b + 1) (dv a b x) = 0)
    (hc : ∀ a b (x : A a b), dh a (b + 1) (dv a b x) = dv (a + 1) b (dh a b x)) :
    IsCochainComplex (Tot A) (dTot A dh dv) := by
  intro n x
  funext ⟨⟨a, b⟩, h⟩
  show dTot A dh dv (n + 1) (dTot A dh dv n x) ⟨(a, b), h⟩ = 0
  rw [dTot_ev]
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
    simp only [dH_zero, dH_succ, dV_zero, dV_succ, dTot_ev, altSign_eq, map_zsmul, map_add,
      map_zero, smul_zero, zero_add, add_zero, hdh, hdv, hc, smul_add, smul_smul] <;>
    first
    | (simp at h; done)
    | (simp [pow_succ]; done)
    | skip

end P1

end OMA.X513
namespace OMA.X513

open OMA.S_mo_513028

section P1b

variable {A : ℕ → ℕ → Type} [∀ a b, AddCommGroup (A a b)]
  {dh : ∀ a b, A a b →+ A (a + 1) b} {dv : ∀ a b, A a b →+ A a (b + 1)}

theorem kf_of {p n : ℕ} {x : Tot A n}
    (h : ∀ a b (hab : a + b = n), a < p → x ⟨(a, b), hab⟩ = 0) : x ∈ koszulFilt A p n := by
  rintro ⟨⟨a, b⟩, hab⟩ ha
  exact h a b hab ha

theorem kf_filtered : IsFilteredComplex (Tot A) (dTot A dh dv) (koszulFilt A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact eq_top_iff.2 fun x _ ab h => absurd h (Nat.not_lt_zero _)
  · intro p n x hx ab hab
    exact hx ab (by omega)
  · intro p n x hx
    exact dTot_filt p n x hx

theorem kf_finite : IsFiniteFiltration (Tot A) (koszulFilt A) := by
  intro n
  refine eq_bot_iff.2 fun x hx => ?_
  show x = 0
  funext ab
  apply hx ab
  have := ab.2
  show ab.1.1 < n + 1
  omega

theorem single_ne {n a b a' b' : ℕ} (h : a + b = n) (h' : a' + b' = n) (v : A a b)
    (hne : (a', b') ≠ (a, b)) :
    (Pi.single (⟨(a, b), h⟩ : { ab : ℕ × ℕ // ab.1 + ab.2 = n }) v : Tot A n) ⟨(a', b'), h'⟩
      = 0 := by
  apply Pi.single_eq_of_ne
  intro e; exact hne (congrArg Subtype.val e)

theorem single_same {n a b : ℕ} (h h' : a + b = n) (v : A a b) :
    (Pi.single (⟨(a, b), h⟩ : { ab : ℕ × ℕ // ab.1 + ab.2 = n }) v : Tot A n) ⟨(a, b), h'⟩
      = v := by
  apply Pi.single_eq_same

theorem leadG (p q n : ℕ) (x : Tot A n) (hx : x ∈ koszulFilt A p n)
    (h : p + (q + 1) = n + 1) :
    dTot A dh dv n x ⟨(p, q + 1), h⟩ = altSign p (dv p q (x ⟨(p, q), by dsimp only; omega⟩)) := by
  rw [dTot_ev]
  rcases p with _ | p
  · rw [dH_zero, dV_succ]; exact zero_add _
  · rw [dH_succ, dV_succ, kf_low hx _ _ _ (by omega), map_zero]; exact zero_add _

theorem lead (p q : ℕ) (x : Tot A (p + q)) (hx : x ∈ koszulFilt A p (p + q))
    (h : p + (q + 1) = p + q + 1) :
    dTot A dh dv (p + q) x ⟨(p, q + 1), h⟩ = altSign p (dv p q (x ⟨(p, q), rfl⟩)) := by
  rw [dTot_ev]
  rcases p with _ | p
  · rw [dH_zero, dV_succ]; exact zero_add _
  · rw [dH_succ, dV_succ, kf_low hx _ _ _ (by omega), map_zero]; exact zero_add _

theorem cyc1_iff (p q : ℕ) (x : Tot A (p + q)) :
    IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 1 p (p + q) x ↔
      x ∈ koszulFilt A p (p + q) ∧ dv p q (x ⟨(p, q), rfl⟩) = 0 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    have := h.2 ⟨(p, q + 1), by dsimp only; omega⟩ (by dsimp only; omega)
    rw [lead p q x h.1] at this
    exact (altSign_eq_zero _ _).1 this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, kf_of fun a b hab ha => ?_⟩
    rcases Nat.lt_or_ge a p with hap | hap
    · exact dTot_filt p _ x h1 ⟨(a, b), hab⟩ hap
    · obtain rfl : p = a := by omega
      obtain rfl : b = q + 1 := by omega
      rw [lead p q x h1, h2, altSign_zero']

theorem bnd1_iff (p q : ℕ) (x : Tot A (p + q)) (hx : x ∈ koszulFilt A p (p + q)) :
    IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 1 p (p + q) x ↔
      IsVertCoboundary A dv p q (x ⟨(p, q), rfl⟩) := by
  rcases q with _ | q
  · rcases p with _ | p
    · show x ∈ koszulFilt A (0 + 1) 0 ↔ x ⟨(0, 0), rfl⟩ = 0
      constructor
      · intro h; exact h ⟨(0, 0), rfl⟩ (by dsimp only; omega)
      · intro h
        refine kf_of fun a b hab ha => ?_
        obtain rfl : a = 0 := by omega
        obtain rfl : b = 0 := by omega
        exact h
    · refine (bound_succ_iff kf_filtered 1 (p + 1) p x).trans ?_
      show _ ↔ x ⟨(p + 1, 0), rfl⟩ = 0
      constructor
      · rintro ⟨y, hy, hxy⟩
        have h1 := hxy ⟨(p + 1, 0), rfl⟩ (by dsimp only; omega)
        have h2 : dTot A dh dv p y ⟨(p + 1, 0), rfl⟩ = 0 := by
          rw [dTot_ev, dH_succ, dV_zero, kf_low hy _ _ _ (by omega), map_zero]; exact add_zero _
        change x ⟨(p + 1, 0), rfl⟩ - dTot A dh dv p y ⟨(p + 1, 0), rfl⟩ = 0 at h1
        rwa [h2, sub_zero] at h1
      · intro h
        refine ⟨0, zero_mem _, ?_⟩
        rw [map_zero, sub_zero]
        refine kf_of fun a b hab ha => ?_
        rcases Nat.lt_or_ge a (p + 1) with hap | hap
        · exact kf_low hx _ _ _ hap
        · obtain rfl : a = p + 1 := by omega
          obtain rfl : b = 0 := by omega
          exact h
  · refine (bound_succ_iff kf_filtered 1 p (p + q) x).trans ?_
    show _ ↔ ∃ v : A p q, dv p q v = x ⟨(p, q + 1), rfl⟩
    rw [Nat.add_sub_cancel]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have h1 := hxy ⟨(p, q + 1), rfl⟩ (by dsimp only; omega)
      change x ⟨(p, q + 1), rfl⟩ - dTot A dh dv (p + q) y ⟨(p, q + 1), rfl⟩ = 0 at h1
      rw [lead p q y hy] at h1
      refine ⟨altSign p (y ⟨(p, q), rfl⟩), ?_⟩
      rw [altSign_map]
      exact (sub_eq_zero.1 h1).symm
    · rintro ⟨v, hv⟩
      set y : Tot A (p + q) := Pi.single ⟨(p, q), rfl⟩ (altSign p v) with hy_def
      have hy : y ∈ koszulFilt A p (p + q) := kf_of fun a b hab ha => by
        rw [hy_def, single_ne]; intro e; simp only [Prod.mk.injEq] at e; omega
      refine ⟨y, hy, kf_of fun a b hab ha => ?_⟩
      rcases Nat.lt_or_ge a p with hap | hap
      · change x ⟨(a, b), hab⟩ - dTot A dh dv (p + q) y ⟨(a, b), hab⟩ = 0
        rw [kf_low hx _ _ _ hap, dTot_filt p _ y hy ⟨(a, b), hab⟩ hap, sub_zero]
      · obtain rfl : a = p := by omega
        obtain rfl : b = q + 1 := by omega
        change x ⟨(a, q + 1), hab⟩ - dTot A dh dv (a + q) y ⟨(a, q + 1), hab⟩ = 0
        rw [lead a q y hy, hy_def, single_same, altSign_map, altSign_altSign, hv, sub_self]

theorem nextG (p q n : ℕ) (x : Tot A n) (h : p + 1 + (q + 1) = n + 1) :
    dTot A dh dv n x ⟨(p + 1, q + 1), h⟩ =
      dh p (q + 1) (x ⟨(p, q + 1), by dsimp only; omega⟩) +
        altSign (p + 1) (dv (p + 1) q (x ⟨(p + 1, q), by dsimp only; omega⟩)) := by
  rw [dTot_ev, dH_succ, dV_succ]

theorem next0 (p n : ℕ) (x : Tot A n) (h : p + 1 + 0 = n + 1) :
    dTot A dh dv n x ⟨(p + 1, 0), h⟩ = dh p 0 (x ⟨(p, 0), by dsimp only; omega⟩) := by
  rw [dTot_ev, dH_succ, dV_zero]; exact add_zero _

theorem lift2 (p q : ℕ) (u : A p q) (hu : dv p q u = 0)
    (hc : IsVertCoboundary A dv (p + 1) q (dh p q u)) :
    ∃ x : Tot A (p + q),
      IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x ∧ x ⟨(p, q), rfl⟩ = u := by
  rcases q with _ | q
  · have hc' : dh p 0 u = 0 := hc
    set x : Tot A (p + 0) := Pi.single ⟨(p, 0), rfl⟩ u with hx_def
    have hxk : x ∈ koszulFilt A p (p + 0) := kf_of fun a b hab ha => by
      rw [hx_def, single_ne]; intro e; simp only [Prod.mk.injEq] at e; omega
    refine ⟨x, ⟨hxk, kf_of fun a b hab ha => ?_⟩, single_same _ _ _⟩
    rcases Nat.lt_or_ge a p with hap | hap
    · exact dTot_filt p _ x hxk ⟨(a, b), hab⟩ hap
    · rcases Nat.eq_or_lt_of_le hap with rfl | hap'
      · obtain rfl : b = 0 + 1 := by omega
        rw [leadG p 0 _ x hxk, hx_def, single_same, hu, altSign_zero']
      · obtain rfl : a = p + 1 := by omega
        obtain rfl : b = 0 := by omega
        rw [next0, hx_def, single_same, hc']
  · obtain ⟨v, hv⟩ := hc
    set x : Tot A (p + (q + 1)) := Pi.single ⟨(p, q + 1), rfl⟩ u +
      Pi.single ⟨(p + 1, q), by dsimp only; omega⟩ (altSign p v) with hx_def
    have hxk : x ∈ koszulFilt A p (p + (q + 1)) := kf_of fun a b hab ha => by
      rw [hx_def, Pi.add_apply, single_ne, single_ne, add_zero]
      · intro e; simp only [Prod.mk.injEq] at e; omega
      · intro e; simp only [Prod.mk.injEq] at e; omega
    have hxpq : x ⟨(p, q + 1), rfl⟩ = u := by
      rw [hx_def, Pi.add_apply, single_same, single_ne, add_zero]
      intro e; simp only [Prod.mk.injEq] at e; omega
    refine ⟨x, ⟨hxk, kf_of fun a b hab ha => ?_⟩, hxpq⟩
    rcases Nat.lt_or_ge a p with hap | hap
    · exact dTot_filt p _ x hxk ⟨(a, b), hab⟩ hap
    · rcases Nat.eq_or_lt_of_le hap with rfl | hap'
      · obtain rfl : b = q + 1 + 1 := by omega
        rw [leadG p (q + 1) _ x hxk]
        rw [show x ⟨(p, q + 1), _⟩ = u from hxpq, hu, altSign_zero']
      · obtain rfl : a = p + 1 := by omega
        obtain rfl : b = q + 1 := by omega
        rw [nextG, show x ⟨(p, q + 1), _⟩ = u from hxpq, hx_def, Pi.add_apply, single_same,
          single_ne, zero_add, altSign_map, hv, altSign_succ, altSign_altSign, add_neg_cancel]
        intro e; simp only [Prod.mk.injEq] at e; omega

end P1b

end OMA.X513
namespace OMA.X513

open OMA.S_mo_513028

section P1c

variable {A : ℕ → ℕ → Type} [∀ a b, AddCommGroup (A a b)]
  {dh : ∀ a b, A a b →+ A (a + 1) b} {dv : ∀ a b, A a b →+ A a (b + 1)}

theorem bnd2_iff (p q : ℕ) (x : Tot A (p + q)) (hx : x ∈ koszulFilt A p (p + q)) :
    IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x ↔
      IsE2Coboundary A dh dv p q (x ⟨(p, q), rfl⟩) := by
  rcases p with _ | p
  · have e : IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 2 0 (0 + q) x ↔
        IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 1 0 (0 + q) x := by
      rcases q with _ | q
      · exact Iff.rfl
      · exact (bound_succ_iff kf_filtered 2 0 (0 + q) x).trans
          (bound_succ_iff kf_filtered 1 0 (0 + q) x).symm
    rw [e, bnd1_iff 0 q x hx]
    rfl
  rcases q with _ | q
  · refine (bound_succ_iff kf_filtered 2 (p + 1) p x).trans ?_
    show _ ↔ ∃ w : A p 0, dv p 0 w = 0 ∧ x ⟨(p + 1, 0), rfl⟩ - dh p 0 w = 0
    rw [show p + 1 + 1 - 2 = p by omega]
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨y ⟨(p, 0), rfl⟩, ?_, ?_⟩
      · have h1 := hxy ⟨(p, 0 + 1), rfl⟩ (by dsimp only; omega)
        change x ⟨(p, 0 + 1), rfl⟩ - dTot A dh dv p y ⟨(p, 0 + 1), rfl⟩ = 0 at h1
        rw [kf_low hx _ _ _ (by omega), leadG p 0 p y hy, zero_sub, neg_eq_zero,
          altSign_eq_zero] at h1
        exact h1
      · have h1 := hxy ⟨(p + 1, 0), rfl⟩ (by dsimp only; omega)
        change x ⟨(p + 1, 0), rfl⟩ - dTot A dh dv p y ⟨(p + 1, 0), rfl⟩ = 0 at h1
        rw [next0] at h1
        exact h1
    · rintro ⟨w, hw, hu⟩
      set y : Tot A p := Pi.single ⟨(p, 0), rfl⟩ w with hy_def
      have hy : y ∈ koszulFilt A p p := kf_of fun a b hab ha => by
        rw [hy_def, single_ne]; intro e; simp only [Prod.mk.injEq] at e; omega
      refine ⟨y, hy, kf_of fun a b hab ha => ?_⟩
      change x ⟨(a, b), hab⟩ - dTot A dh dv p y ⟨(a, b), hab⟩ = 0
      rcases Nat.lt_or_ge a p with hap | hap
      · rw [kf_low hx _ _ _ (by omega), dTot_filt p _ y hy ⟨(a, b), hab⟩ hap, sub_zero]
      · rcases Nat.eq_or_lt_of_le hap with rfl | hap'
        · obtain rfl : b = 0 + 1 := by omega
          rw [kf_low hx _ _ _ (by omega), leadG p 0 p y hy, hy_def, single_same, hw,
            altSign_zero', sub_zero]
        · obtain rfl : a = p + 1 := by omega
          obtain rfl : b = 0 := by omega
          rw [next0, hy_def, single_same]
          exact hu
  · refine (bound_succ_iff kf_filtered 2 (p + 1) (p + 1 + q) x).trans ?_
    show _ ↔ ∃ w : A p (q + 1), dv p (q + 1) w = 0 ∧
      ∃ v : A (p + 1) q, dv (p + 1) q v = x ⟨(p + 1, q + 1), rfl⟩ - dh p (q + 1) w
    rw [show p + 1 + 1 - 2 = p by omega]
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨y ⟨(p, q + 1), by dsimp only; omega⟩, ?_, ?_⟩
      · have h1 := hxy ⟨(p, q + 1 + 1), by dsimp only; omega⟩ (by dsimp only; omega)
        change x ⟨(p, q + 1 + 1), _⟩ - dTot A dh dv (p + 1 + q) y ⟨(p, q + 1 + 1), _⟩ = 0 at h1
        rw [kf_low hx _ _ _ (by omega), leadG p (q + 1) _ y hy, zero_sub, neg_eq_zero,
          altSign_eq_zero] at h1
        exact h1
      · refine ⟨altSign (p + 1) (y ⟨(p + 1, q), rfl⟩), ?_⟩
        have h1 := hxy ⟨(p + 1, q + 1), by dsimp only; omega⟩ (by dsimp only; omega)
        change x ⟨(p + 1, q + 1), _⟩ - dTot A dh dv (p + 1 + q) y ⟨(p + 1, q + 1), _⟩ = 0 at h1
        rw [nextG] at h1
        rw [altSign_map]
        rw [sub_eq_zero] at h1
        rw [h1]; abel
    · rintro ⟨w, hw, v, hv⟩
      set y : Tot A (p + 1 + q) := Pi.single ⟨(p, q + 1), by dsimp only; omega⟩ w +
        Pi.single ⟨(p + 1, q), rfl⟩ (altSign (p + 1) v) with hy_def
      have hy : y ∈ koszulFilt A p (p + 1 + q) := kf_of fun a b hab ha => by
        rw [hy_def, Pi.add_apply, single_ne, single_ne, add_zero]
        · intro e; simp only [Prod.mk.injEq] at e; omega
        · intro e; simp only [Prod.mk.injEq] at e; omega
      have hyw : y ⟨(p, q + 1), by dsimp only; omega⟩ = w := by
        rw [hy_def, Pi.add_apply, single_same, single_ne, add_zero]
        intro e; simp only [Prod.mk.injEq] at e; omega
      have hyv : y ⟨(p + 1, q), rfl⟩ = altSign (p + 1) v := by
        rw [hy_def, Pi.add_apply, single_same, single_ne, zero_add]
        intro e; simp only [Prod.mk.injEq] at e; omega
      refine ⟨y, hy, kf_of fun a b hab ha => ?_⟩
      change x ⟨(a, b), hab⟩ - dTot A dh dv (p + 1 + q) y ⟨(a, b), hab⟩ = 0
      rcases Nat.lt_or_ge a p with hap | hap
      · rw [kf_low hx _ _ _ (by omega), dTot_filt p _ y hy ⟨(a, b), hab⟩ hap, sub_zero]
      · rcases Nat.eq_or_lt_of_le hap with rfl | hap'
        · obtain rfl : b = q + 1 + 1 := by omega
          rw [kf_low hx _ _ _ (by omega), leadG p (q + 1) _ y hy, hyw, hw,
            altSign_zero', sub_zero]
        · obtain rfl : a = p + 1 := by omega
          obtain rfl : b = q + 1 := by omega
          rw [nextG, hyw, hyv, altSign_map, altSign_altSign, hv]
          abel

theorem cyc2 (p q : ℕ) (x : Tot A (p + q))
    (hcyc : IsSSCycle (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x) :
    dv p q (x ⟨(p, q), rfl⟩) = 0 ∧
      IsVertCoboundary A dv (p + 1) q (dh p q (x ⟨(p, q), rfl⟩)) ∧
      (IsSSBound (Tot A) (dTot A dh dv) (koszulFilt A) 2 p (p + q) x ↔
        IsE2Coboundary A dh dv p q (x ⟨(p, q), rfl⟩)) := by
  refine ⟨?_, ?_, bnd2_iff p q x hcyc.1⟩
  · have := hcyc.2 ⟨(p, q + 1), by dsimp only; omega⟩ (by dsimp only; omega)
    rw [leadG p q _ x hcyc.1] at this
    exact (altSign_eq_zero _ _).1 this
  · have h1 := hcyc.2 ⟨(p + 1, q), by dsimp only; omega⟩ (by dsimp only; omega)
    rcases q with _ | q
    · rw [next0] at h1
      exact h1
    · rw [nextG] at h1
      refine ⟨altSign p (x ⟨(p + 1, q), by dsimp only; omega⟩), ?_⟩
      rw [altSign_map]
      rw [altSign_succ] at h1
      exact (eq_of_add_neg_eq_zero h1).symm

end P1c

end OMA.X513
namespace OMA.X513

open OMA.S_mo_513028

theorem bound0_iff {C : ℕ → Type} [∀ n, AddCommGroup (C n)] {d : ∀ n, C n →+ C (n + 1)}
    {F : ℕ → ∀ n, AddSubgroup (C n)} (p n : ℕ) (x : C n) :
    IsSSBound C d F 0 p n x ↔ x ∈ F (p + 1) n := by
  cases n <;> simp [IsSSBound]

end OMA.X513

open OMA.S_mo_513028 OMA.X513 in
theorem OMA.solution : type_of% @OMA.S_mo_513028.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ dh dv hdh hdv hc
    refine ⟨dTot_sq hdh hdv hc, kf_filtered, kf_finite, ?_, ?_⟩
    · intro p q x
      refine ⟨cyc1_iff p q x, fun h => bnd1_iff p q x ((cyc1_iff p q x).1 h).1⟩
    · intro p q
      exact ⟨fun u hu hcob => lift2 p q u hu hcob, fun x hx => cyc2 p q x hx⟩
  · intro A _ dh dv Φ hΦ
    have hfm : IsFilteredMap (Tot A) (koszulFilt A) (Tot A) (koszulFilt A) Φ := by
      intro p n x hx
      have h1 := hΦ p n x hx
      have h2 : Φ n x = (Φ n x - x) + x := by abel
      rw [h2]
      exact add_mem ((kf_filtered (dh := dh) (dv := dv)).2.1 p n h1) hx
    refine ⟨hfm, fun p n => ⟨?_, ?_⟩⟩
    · intro x hx hb
      rw [bound0_iff] at hb ⊢
      have h1 := hΦ p n x hx.1
      have h2 : x = Φ n x - (Φ n x - x) := by abel
      rw [h2]
      exact sub_mem hb h1
    · intro x' hx'
      refine ⟨x', hx', ?_⟩
      rw [bound0_iff, ← neg_sub]
      exact neg_mem (hΦ p n x' hx'.1)
  · intro C _ d F C' _ d' G φ hC hC' hF hG hφ hφF
    exact part3 hC hC' hF hG hφ hφF
