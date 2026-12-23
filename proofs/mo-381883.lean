import OMAStatements.S_mo_381883
import Mathlib.Data.Nat.Pairing

open OMA.S_mo_381883 Cardinal

namespace OMA.P_mo_381883

noncomputable abbrev a (n : ℕ) : Cardinal.{0} := Cardinal.aleph n

theorem a_lt (n : ℕ) : a n < alephOmega :=
  aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)

theorem omega_ge : ℵ₀ ≤ alephOmega :=
  aleph0_le_aleph _

theorem a_sup : (⨆ n, a n) = alephOmega := by
  unfold a alephOmega
  rw [← Ordinal.iSup_natCast, isNormal_aleph.map_iSup (show BddAbove (Set.range (Nat.cast : ℕ → Ordinal.{0})) from ⟨Ordinal.omega0, by rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩)]

theorem a_cofinal {c : Cardinal.{0}} (hc : c < alephOmega) : ∃ n, c < a n := by
  rw [← a_sup] at hc
  exact exists_lt_of_lt_ciSup' hc

theorem product_power : 2 ^ alephOmega = Cardinal.prod (fun n => 2 ^ a n) := by
  have hs : Cardinal.sum a = alephOmega := by
    rw [sum_eq_iSup_of_mk_le_iSup (by rw [mk_nat]), a_sup]
    rw [a_sup, mk_nat]
    exact omega_ge
  rw [← hs, power_sum]

theorem product_lower (h : IsStrongLimit alephOmega) :
    Cardinal.prod (fun n => 2 ^ a n) ≤ Cardinal.prod a := by
  classical
  choose m hm using fun n => a_cofinal (h.isStrongPrelimit (a_lt n))
  have hb (n : ℕ) : 2 ^ a n ≤ a (Nat.pair n (m n)) :=
    (hm n).le.trans (aleph_le_aleph.mpr (by exact_mod_cast Nat.right_le_pair n (m n)))
  have he (n : ℕ) : Nonempty (((2 : Cardinal.{0}) ^ a n).out ↪ (a (Nat.pair n (m n))).out) := by
    rw [← Cardinal.le_def, mk_out, mk_out]
    exact hb n
  let e n := Classical.choice (he n)
  have hd (n j : ℕ) : Nonempty (a (Nat.pair n j)).out := by
    rw [← Cardinal.mk_ne_zero_iff, mk_out]
    exact (aleph0_pos.trans_le (aleph0_le_aleph _)).ne'
  let F (f : ∀ n : ℕ, ((2 : Cardinal.{0}) ^ a n).out) (p : ℕ × ℕ) : (a (Nat.pair p.1 p.2)).out :=
    Function.update (fun j => Classical.choice (hd p.1 j)) (m p.1) (e p.1 (f p.1)) p.2
  have hF : Function.Injective F := by
    intro f g hfg
    funext n
    apply (e n).injective
    simpa [F] using congrFun hfg (n, m n)
  calc
    _ = #(∀ n : ℕ, ((2 : Cardinal.{0}) ^ a n).out) := rfl
    _ ≤ #(∀ p : ℕ × ℕ, (a (Nat.pair p.1 p.2)).out) := mk_le_of_injective hF
    _ = #(∀ n : ℕ, (a n).out) :=
      mk_congr (Equiv.piCongrLeft (fun n => (a n).out) Nat.pairEquiv)
    _ = _ := rfl

theorem omega_power : alephOmega ^ ℵ₀ ≤ 2 ^ alephOmega := by
  calc
    _ ≤ (2 ^ alephOmega) ^ ℵ₀ := power_le_power_right (cantor _).le
    _ = _ := by rw [← power_mul, mul_aleph0_eq omega_ge]

theorem product_upper : Cardinal.prod a ≤ alephOmega ^ ℵ₀ := by
  rw [← mk_nat, ← prod_const']
  exact prod_le_prod _ _ fun n => (a_lt n).le

theorem cover_bound (h : IsStrongLimit alephOmega)
    (C : Set (Set (Set.Iio alephOmega.ord)))
    (hs : ∀ S ∈ C, #S < lift.{1, 0} alephOmega)
    (hc : ∀ f : ℕ → Set.Iio alephOmega.ord, ∃ S ∈ C, Set.range f ⊆ S) :
    lift.{1, 0} (alephOmega ^ ℵ₀) ≤ max (#C) (lift.{1, 0} alephOmega) := by
  classical
  have h0 : ℵ₀ < lift.{1, 0} alephOmega :=
    aleph0_lt_lift.mpr (by simpa [a] using a_lt 0)
  have hl {x : Cardinal.{1}} (hx : x < lift.{1, 0} alephOmega) :
      2 ^ x < lift.{1, 0} alephOmega := by
    obtain ⟨y, hy, rfl⟩ := lt_lift_iff.mp hx
    rw [← lift_two_power, lift_lt]
    exact h.isStrongPrelimit hy
  have hfib (S : C) : #(ℕ → (S : Set (Set.Iio alephOmega.ord))) ≤ lift.{1, 0} alephOmega := by
    let x := max (#(S : Set (Set.Iio alephOmega.ord))) ℵ₀
    have hx : x < lift.{1, 0} alephOmega := max_lt (hs S S.property) h0
    have hx0 : ℵ₀ ≤ x := le_max_right _ _
    simp only [mk_arrow, lift_uzero, mk_nat, lift_aleph0]
    calc
      _ ≤ x ^ ℵ₀ := power_le_power_right (le_max_left _ _)
      _ ≤ x ^ x := power_le_power_left (aleph0_pos.trans_le hx0).ne' hx0
      _ = 2 ^ x := power_self_eq hx0
      _ ≤ _ := (hl hx).le
  have hsurj : Function.Surjective
      (fun v : Σ S : C, ℕ → (S : Set (Set.Iio alephOmega.ord)) => fun n => (v.2 n).val) := by
    intro f
    obtain ⟨S, hS, hf⟩ := hc f
    exact ⟨⟨⟨S, hS⟩, fun n => ⟨f n, hf ⟨n, rfl⟩⟩⟩, rfl⟩
  calc
    _ = #(ℕ → Set.Iio alephOmega.ord) := by simp [mk_arrow, mk_nat, lift_power]
    _ ≤ #(Σ S : C, ℕ → (S : Set (Set.Iio alephOmega.ord))) := mk_le_of_surjective hsurj
    _ ≤ #C * lift.{1, 0} alephOmega := by
      rw [mk_sigma, ← sum_const']
      exact sum_le_sum _ _ hfib
    _ ≤ _ := mul_le_max_of_aleph0_le_right h0.le

theorem nice_bound (P : Type) [Preorder P] (κ : Cardinal.{0}) (hk : κ ≤ alephOmega)
    (hp : #P ≤ 2 ^ alephOmega) (ha : ∀ A : Set P, IsForcingAntichain A → #A ≤ κ) :
    #(NiceName P) ≤ lift.{1, 0} (2 ^ alephOmega) := by
  classical
  let T := { A : Set P // IsForcingAntichain A }
  have he (A : T) : Nonempty ((A : Set P) ↪ κ.out) := by
    rw [← Cardinal.le_def, mk_out]
    exact ha A A.property
  let e n := Classical.choice (he n)
  let F (A : T) (i : κ.out) : Option P :=
    if h : ∃ p : (A : Set P), e A p = i then some h.choose.val else none
  have hF (A : T) (p : P) : (∃ i, F A i = some p) ↔ p ∈ (A : Set P) := by
    constructor
    · rintro ⟨i, hi⟩
      unfold F at hi
      split at hi
      · rename_i h
        have eq : h.choose.val = p := Option.some.inj hi
        exact eq ▸ h.choose.property
      · cases hi
    · intro hp'
      let q : (A : Set P) := ⟨p, hp'⟩
      have h : ∃ q' : (A : Set P), e A q' = e A q := ⟨q, rfl⟩
      refine ⟨e A q, ?_⟩
      have eq : h.choose = q := (e A).injective h.choose_spec
      simp [F, h, eq, q, hp']
  have hF_inj : Function.Injective F := by
    intro A B eq
    apply Subtype.ext
    ext p
    rw [← hF A p, ← hF B p, eq]
  have hi : ℵ₀ ≤ (2 : Cardinal.{0}) ^ alephOmega := omega_ge.trans (cantor _).le
  have hT : #T ≤ (2 ^ alephOmega) ^ κ := by
    apply (mk_le_of_injective hF_inj).trans
    simp only [mk_arrow, lift_id, mk_out, mk_option]
    apply power_le_power_right
    calc
      _ ≤ 2 ^ alephOmega + 1 := add_le_add_left hp _
      _ = _ := add_eq_left hi (one_le_aleph0.trans hi)
  change #(Set.Iio alephOmega.ord → T) ≤ _
  simp only [mk_arrow, mk_Iio_ordinal, card_ord, lift_id, lift_uzero]
  calc
    _ ≤ (lift.{1, 0} ((2 ^ alephOmega) ^ κ)) ^ lift.{1, 0} alephOmega :=
      power_le_power_right (lift_le.mpr hT)
    _ ≤ _ := by
      rw [← lift_power, lift_le, ← power_mul (a := (2 : Cardinal) ^ alephOmega), ← power_mul]
      have hm : κ * alephOmega ≤ alephOmega := by
        simpa only [mul_eq_self omega_ge] using mul_le_mul_left hk alephOmega
      calc
        _ ≤ (2 : Cardinal.{0}) ^ (alephOmega * alephOmega) :=
          power_le_power_left two_ne_zero (mul_le_mul_right hm _)
        _ = _ := by rw [mul_eq_self omega_ge]

end OMA.P_mo_381883

open OMA.P_mo_381883

theorem OMA.solution : type_of% @OMA.S_mo_381883.main := by
  have hchar : IsStrongLimit alephOmega ↔ ∀ n : ℕ, 2 ^ a n < alephOmega := by
    refine ⟨fun h n => h.isStrongPrelimit (a_lt n), fun h => ⟨(aleph0_pos.trans_le omega_ge).ne', ?_⟩⟩
    intro c hc
    obtain ⟨n, hn⟩ := a_cofinal hc
    exact (power_le_power_left two_ne_zero hn.le).trans_lt (h n)
  refine ⟨⟨?_, hchar⟩, ⟨?_, ?_⟩, ⟨product_power, ?_⟩, ?_, nice_bound⟩
  · rw [alephOmega, ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  · exact lt_cof_ord_power omega_ge (by exact one_lt_two)
  · rw [← succ_aleph]
    exact Order.succ_le_of_lt (cantor _)
  · intro h
    have hl : 2 ^ alephOmega ≤ Cardinal.prod a := product_power ▸ product_lower h
    exact ⟨le_antisymm (hl.trans product_upper) omega_power,
      le_antisymm (omega_power.trans hl) product_upper⟩
  · intro h C hs hc
    have he : 2 ^ alephOmega = alephOmega ^ ℵ₀ :=
      le_antisymm ((product_power ▸ product_lower h : 2 ^ alephOmega ≤ Cardinal.prod a).trans
        product_upper) omega_power
    rw [he]
    exact cover_bound h C hs hc
