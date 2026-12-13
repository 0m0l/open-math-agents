import OMAStatements.S_mo_125213

/-!
# Disproof of MathOverflow #125213

Counterexample: R = Q, G = (Z/2)^3 ⋊ Z (Z acting by cyclic shift), S = Q[G].
The four G-orbits of characters of K = (Z/2)^3 yield orthogonal central idempotents
E0, E1, E2, E3 ∈ Q[K] splitting Q[G] into prime rings, so every minimal prime ideal of Q[G]
is controlled by the finite subgroup K. Yet P2 = (1 - E2) Q[G] (weight-2 orbit) cannot equal
Q[G] q for any finite H ≤ G and prime ideal q of Q[H], because any prime q ⊆ P2 forces
1 - h ∈ q for all h ∈ H, hence q ⊆ ker(aug), whereas E0 ∈ P2 has aug(E0) = 1.
-/

namespace OMA.P125213

open OMA.S_mo_125213

abbrev K := ZMod 3 → ZMod 2
abbrev L := AddMonoidAlgebra ℚ ℤ

def shift (n : ℤ) (k : K) : K := fun i => k (i - (n : ZMod 3))

@[simp] lemma shift_zero (k : K) : shift 0 k = k := by ext i; simp [shift]
lemma shift_shift (m n : ℤ) (k : K) : shift m (shift n k) = shift (m + n) k := by
  ext i; simp [shift, sub_sub]
lemma shift_add (n : ℤ) (k₁ k₂ : K) : shift n (k₁ + k₂) = shift n k₁ + shift n k₂ := by
  ext i; simp [shift]
@[simp] lemma shift_zero_vec (n : ℤ) : shift n 0 = 0 := by ext i; simp [shift]
lemma shift_zmod3_zero {n : ℤ} (hn : (n : ZMod 3) = 0) (k : K) : shift n k = k := by
  ext i; simp [shift, hn]
lemma k_add_self (k : K) : k + k = 0 := by
  ext i; exact (show ∀ x : ZMod 2, x + x = 0 by decide) (k i)

structure G where
  k : K
  n : ℤ
  deriving DecidableEq

lemma G.ext {a b : G} (hk : a.k = b.k) (hn : a.n = b.n) : a = b := by
  cases a; cases b; simp_all

instance : Group G where
  mul a b := ⟨a.k + shift a.n b.k, a.n + b.n⟩
  one := ⟨0, 0⟩
  inv a := ⟨shift (-a.n) a.k, -a.n⟩
  mul_assoc a b c := G.ext
    (by change (a.k + shift a.n b.k) + shift (a.n + b.n) c.k = a.k + shift a.n (b.k + shift b.n c.k)
        rw [shift_add, shift_shift, add_assoc])
    (by change a.n + b.n + c.n = a.n + (b.n + c.n); omega)
  one_mul a := G.ext (by change 0 + shift 0 a.k = a.k; simp) (by change 0 + a.n = a.n; omega)
  mul_one a := G.ext (by change a.k + shift a.n 0 = a.k; simp) (by change a.n + 0 = a.n; omega)
  inv_mul_cancel a := G.ext
    (by change shift (-a.n) a.k + shift (-a.n) a.k = 0; exact k_add_self _)
    (by change -a.n + a.n = 0; omega)

@[simp] lemma G.one_k : (1 : G).k = 0 := rfl
@[simp] lemma G.one_n : (1 : G).n = 0 := rfl
@[simp] lemma G.mul_k (a b : G) : (a * b).k = a.k + shift a.n b.k := rfl
@[simp] lemma G.mul_n (a b : G) : (a * b).n = a.n + b.n := rfl
@[simp] lemma G.inv_k (a : G) : a⁻¹.k = shift (-a.n) a.k := rfl
@[simp] lemma G.inv_n (a : G) : a⁻¹.n = -a.n := rfl

lemma G.pow_n (g : G) (m : ℕ) : (g ^ m).n = m * g.n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, G.mul_n, ih]; push_cast; ring

lemma G.zpow_n (g : G) (m : ℤ) : (g ^ m).n = m * g.n := by
  cases m with
  | ofNat m => simpa using G.pow_n g m
  | negSucc m => rw [zpow_negSucc, G.inv_n, G.pow_n, Int.negSucc_eq]; push_cast; ring

def toZMod3 : G →* Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (g.n : ZMod 3)
  map_one' := by simp
  map_mul' a b := by simp [← ofAdd_add]

lemma G_isFGAbelianByFinite : IsFGAbelianByFinite G := by
  refine ⟨toZMod3.ker, toZMod3.normal_ker, ?_, ?_,
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange toZMod3).symm.toEquiv⟩
  · intro a b
    have ha : (a.1.n : ZMod 3) = 0 := by simpa [toZMod3] using a.2
    have hb : (b.1.n : ZMod 3) = 0 := by simpa [toZMod3] using b.2
    exact Subtype.ext (G.ext
      (by simp [shift_zmod3_zero ha, shift_zmod3_zero hb, add_comm])
      (by change a.1.n + b.1.n = b.1.n + a.1.n; omega))
  · let e : ZMod 3 → toZMod3.ker := fun i => ⟨⟨Pi.single i 1, 0⟩, by simp [toZMod3]⟩
    let t3 : toZMod3.ker := ⟨⟨0, 3⟩, by change Multiplicative.ofAdd ((3 : ℤ) : ZMod 3) = 1; decide⟩
    refine Group.fg_iff.mpr ⟨{e 0, e 1, e 2, t3}, eq_top_iff.mpr fun x _ => ?_, Set.toFinite _⟩
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.1.n 3).mp (by simpa [toZMod3] using x.2)
    have hpow_e : ∀ (i : ZMod 3) (m : ℕ), (e i ^ m).1 = ⟨(m : ZMod 2) • Pi.single i 1, 0⟩ := by
      intro i m; induction m with
      | zero => exact G.ext (by simp) rfl
      | succ m ih => exact G.ext (by simp [pow_succ, ih, add_smul, e]) (by simp [pow_succ, ih, e])
    have hpow_t : (t3 ^ q).1 = ⟨0, 3 * q⟩ := by
      have hk : ∀ m : ℕ, (t3.1 ^ m).k = 0 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => simp [pow_succ, ih, t3]
      refine G.ext ?_ (by change (t3.1 ^ q).n = 3 * q; rw [G.zpow_n]; change q * 3 = 3 * q; ring)
      cases q with
      | ofNat m => simpa using hk m
      | negSucc m => change (t3.1 ^ (m + 1))⁻¹.k = 0; simp [hk (m + 1)]
    have heq : e 0 ^ (x.1.k 0).val * e 1 ^ (x.1.k 1).val * e 2 ^ (x.1.k 2).val * t3 ^ q = x := by
      apply Subtype.ext; simp only [Subgroup.coe_mul, hpow_e, hpow_t]
      refine G.ext ?_ (by change 0 + 0 + 0 + 3 * q = x.1.n; omega)
      have hk : ∀ f : K,
          f 0 • Pi.single (0 : ZMod 3) (1 : ZMod 2) + f 1 • Pi.single 1 1 + f 2 • Pi.single 2 1 =
            f := by decide
      simpa using hk x.1.k
    rw [← heq]
    refine mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_ <;>
      first
      | exact pow_mem (Subgroup.subset_closure (by simp)) _
      | exact zpow_mem (Subgroup.subset_closure (by simp)) _

abbrev S := MonoidAlgebra ℚ G

noncomputable def cpG : CrossedProduct ℚ G S where
  coeff := MonoidAlgebra.singleOneRingHom
  unit g := ⟨MonoidAlgebra.single g 1, MonoidAlgebra.single g⁻¹ 1,
    by rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]; rfl,
    by rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]; rfl⟩
  aut _ := RingEquiv.refl ℚ
  cocycle _ _ := 1
  unit_one := by ext; rfl
  unit_mul_coeff g r := by
    change MonoidAlgebra.single g 1 * MonoidAlgebra.single 1 r =
      MonoidAlgebra.single 1 r * MonoidAlgebra.single g 1
    simp [MonoidAlgebra.single_mul_single]
  unit_mul g h := by
    change MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 =
      MonoidAlgebra.single 1 1 * MonoidAlgebra.single (g * h) 1
    simp [MonoidAlgebra.single_mul_single]
  basis s := by
    have hsum : ∀ f : G →₀ ℚ, f.sum (fun g r => (MonoidAlgebra.singleOneRingHom r : S) *
        MonoidAlgebra.single g (1 : ℚ)) = MonoidAlgebra.ofCoeff f := fun f => by
      have : f.sum (fun g r => MonoidAlgebra.single g r) = MonoidAlgebra.ofCoeff f :=
        MonoidAlgebra.sum_coeff_single (MonoidAlgebra.ofCoeff f)
      rw [← this]
      exact Finsupp.sum_congr fun g _ => by
        change MonoidAlgebra.single 1 (f g) * MonoidAlgebra.single g 1 = MonoidAlgebra.single g (f g)
        simp [MonoidAlgebra.single_mul_single]
    refine ⟨s.coeff, ?_, fun f hf => ?_⟩
    · change s = s.coeff.sum (fun g r => (MonoidAlgebra.singleOneRingHom r : S) *
        MonoidAlgebra.single g (1 : ℚ))
      rw [hsum, MonoidAlgebra.ofCoeff_coeff]
    · change s = f.sum (fun g r => (MonoidAlgebra.singleOneRingHom r : S) *
        MonoidAlgebra.single g (1 : ℚ)) at hf
      rw [hsum] at hf; exact MonoidAlgebra.ofCoeff_injective hf.symm

lemma mem_subring_iff {H : Subgroup G} {x : S} :
    x ∈ cpG.subring H ↔ ∀ g ∈ x.coeff.support, g ∈ H := by
  constructor
  · intro hx
    refine Subring.closure_induction ?_ (fun g hg => by simp at hg) ?_ ?_ ?_ ?_ hx
    · rintro _ (⟨r, rfl⟩ | ⟨⟨h, hh⟩, rfl⟩) g hg
      · by_contra hne
        have h1 : g ≠ 1 := fun h => hne (h ▸ H.one_mem)
        exact Finsupp.mem_support_iff.mp hg (by
          change (MonoidAlgebra.single (1 : G) r).coeff g = 0
          rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h1])
      · by_contra hne
        have h1 : g ≠ h := fun e => hne (e ▸ hh)
        exact Finsupp.mem_support_iff.mp hg (by
          change (MonoidAlgebra.single h (1 : ℚ)).coeff g = 0
          rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h1])
    · intro g hg
      by_contra hne
      have h1 : g ≠ 1 := fun h => hne (h ▸ H.one_mem)
      exact Finsupp.mem_support_iff.mp hg (by
        rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h1])
    · intro a b _ _ ha hb g hg
      rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
      · exact ha g h
      · exact hb g h
    · intro a _ ha g hg; exact ha g (by simpa using hg)
    · intro a b _ _ ha hb g hg
      rcases Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset a b hg) with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
      exact H.mul_mem (ha g₁ hg₁) (hb g₂ hg₂)
  · intro hx
    rw [← MonoidAlgebra.sum_coeff_single x]; unfold Finsupp.sum
    refine Subring.sum_mem _ fun g hg => ?_
    have heq : MonoidAlgebra.single g (x.coeff g) = cpG.coeff (x.coeff g) * (cpG.unit g : S) := by
      change MonoidAlgebra.single g (x.coeff g) =
        MonoidAlgebra.single 1 (x.coeff g) * MonoidAlgebra.single g 1
      simp [MonoidAlgebra.single_mul_single]
    rw [heq]
    exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨x.coeff g, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨⟨g, hx g hg⟩, rfl⟩))

def chi1 (x : ZMod 2) : ℚ := if x = 0 then 1 else -1
def chi (u k : K) : ℚ := ∏ i : ZMod 3, chi1 (u i * k i)

@[simp] lemma chi_zero_right (u : K) : chi u 0 = 1 := by simp [chi, chi1]
@[simp] lemma chi_zero_left (k : K) : chi 0 k = 1 := by simp [chi, chi1]
lemma chi_comm (u k : K) : chi u k = chi k u := by simp only [chi, mul_comm]

lemma chi_add_right (u k₁ k₂ : K) : chi u (k₁ + k₂) = chi u k₁ * chi u k₂ := by
  simp only [chi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : ∀ a b c : ZMod 2, chi1 (a * (b + c)) = chi1 (a * b) * chi1 (a * c) := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [chi1] <;> decide
  exact h (u i) (k₁ i) (k₂ i)

lemma chi_add_left (u₁ u₂ k : K) : chi (u₁ + u₂) k = chi u₁ k * chi u₂ k := by
  rw [chi_comm, chi_add_right, chi_comm, chi_comm u₂]

lemma chi_shift (n : ℤ) (u k : K) : chi u (shift n k) = chi (shift (-n) u) k :=
  Fintype.prod_equiv (Equiv.subRight (n : ZMod 3)) _ _ fun i => by simp [shift]

lemma sum_chi (u : K) : (∑ k : K, chi u k) = if u = 0 then 8 else 0 := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [if_neg hu]
    have hex : ∃ i : ZMod 3, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨i, hi⟩ := hex
    let d : K := Pi.single i 1
    have hchid : chi u d = -1 := by
      unfold chi
      rw [Finset.prod_eq_single i]
      · simp only [d, Pi.single_eq_same, mul_one, chi1, if_neg hi]
      · intro j _ hj; simp [d, Pi.single_eq_of_ne hj, chi1]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum : (∑ k : K, chi u k) = chi u d * ∑ k : K, chi u k := by
      rw [Finset.mul_sum]
      exact (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun k => (chi_add_right u d k).symm).symm
    rw [hchid] at hsum; linarith

lemma sum_chi_mul_chi (u v : K) : (∑ k : K, chi u k * chi v k) = if u = v then 8 else 0 := by
  have h : (∑ k : K, chi u k * chi v k) = ∑ k : K, chi (u + v) k :=
    Finset.sum_congr rfl fun k _ => (chi_add_left u v k).symm
  rw [h, sum_chi]
  have huv : u + v = 0 ↔ u = v := ⟨fun h0 => by
    calc u = (u + v) + v := by rw [add_assoc, k_add_self, add_zero]
      _ = v := by rw [h0, zero_add], fun h0 => h0 ▸ k_add_self u⟩
  simp [huv]

noncomputable def idem (u : K) : S := ∑ k : K, MonoidAlgebra.single (⟨k, 0⟩ : G) (chi u k / 8)

lemma single_k_mul_coeff (k₁ : K) (c : ℚ) (x : S) (g : G) :
    (MonoidAlgebra.single (⟨k₁, 0⟩ : G) c * x).coeff g = c * x.coeff ⟨g.k + k₁, g.n⟩ := by
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  have hiff : ∀ m₂ : G, (⟨k₁, 0⟩ : G) * m₂ = g ↔ m₂ = ⟨g.k + k₁, g.n⟩ := fun m₂ => by
    constructor
    · intro h
      refine G.ext ?_ (by simpa using congrArg G.n h)
      have hk := congrArg G.k h; simp only [G.mul_k, shift_zero] at hk
      rw [← hk, add_comm, ← add_assoc, k_add_self, zero_add]
    · rintro rfl; exact G.ext (by simp [add_comm, ← add_assoc, k_add_self]) (by simp)
  simp only [hiff]
  rw [Finsupp.sum_eq_single ⟨g.k + k₁, g.n⟩ (fun _ _ h => if_neg h) (by simp)]
  simp

lemma idem_mul_coeff (u : K) (x : S) (g : G) :
    (idem u * x).coeff g = (1 / 8 : ℚ) * chi u g.k * ∑ k : K, chi u k * x.coeff ⟨k, g.n⟩ := by
  unfold idem
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [single_k_mul_coeff]
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft g.k) _ _ fun k => ?_
  change (chi u k / 8) * x.coeff ⟨g.k + k, g.n⟩ =
    1 / 8 * chi u g.k * (chi u (g.k + k) * x.coeff ⟨g.k + k, g.n⟩)
  have hsq : chi u g.k * chi u g.k = 1 := by
    rw [← chi_add_right, k_add_self, chi_zero_right]
  rw [chi_add_right]
  calc chi u k / 8 * x.coeff ⟨g.k + k, g.n⟩
      = 1 / 8 * (1 : ℚ) * chi u k * x.coeff ⟨g.k + k, g.n⟩ := by ring
    _ = 1 / 8 * (chi u g.k * chi u g.k) * chi u k * x.coeff ⟨g.k + k, g.n⟩ := by rw [hsq]
    _ = 1 / 8 * chi u g.k * (chi u g.k * chi u k * x.coeff ⟨g.k + k, g.n⟩) := by ring

lemma idem_coeff (u : K) (g : G) : (idem u).coeff g = if g.n = 0 then chi u g.k / 8 else 0 := by
  unfold idem; rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hn : g.n = 0
  · rw [if_pos hn, Finset.sum_eq_single g.k]
    · rw [show (⟨g.k, 0⟩ : G) = g from G.ext rfl hn.symm]; simp [MonoidAlgebra.coeff_single]
    · intro k _ hne
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h => hne (congrArg G.k h).symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hn]
    exact Finset.sum_eq_zero fun k _ => by
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (fun h => hn (congrArg G.n h))]

lemma idem_mul_idem (u v : K) : idem u * idem v = if u = v then idem u else 0 := by
  apply MonoidAlgebra.coeff_injective; ext g; rw [idem_mul_coeff]
  by_cases hn : g.n = 0
  · simp only [idem_coeff, hn, ↓reduceIte]
    rw [show (∑ k : K, chi u k * (chi v k / 8)) = (∑ k : K, chi u k * chi v k) / 8 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring, sum_chi_mul_chi]
    split_ifs <;> simp [idem_coeff, hn]
    ring
  · simp only [idem_coeff, hn, ↓reduceIte]; split_ifs <;> simp [idem_coeff, hn]

lemma single_mul_idem (g : G) (u : K) :
    MonoidAlgebra.single g 1 * idem u = idem (shift g.n u) * MonoidAlgebra.single g 1 := by
  unfold idem; rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv ⟨shift g.n, shift (-g.n), fun k => by rw [shift_shift]; simp,
    fun k => by rw [shift_shift]; simp⟩ _ _ fun k => ?_
  simp only [Equiv.coe_fn_mk, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  rw [show g * ⟨k, 0⟩ = ⟨shift g.n k, 0⟩ * g from G.ext (by simp [add_comm]) (by simp),
    show chi u k = chi (shift g.n u) (shift g.n k) by rw [chi_shift, shift_shift]; simp]

def w1 (j : ZMod 3) : K := fun i => if i = j then 1 else 0
def w2 (j : ZMod 3) : K := fun i => if i = j then 0 else 1

lemma shift_w1 (n : ℤ) (j : ZMod 3) : shift n (w1 j) = w1 (j + (n : ZMod 3)) := by
  ext i; simp [shift, w1, sub_eq_iff_eq_add]
lemma shift_w2 (n : ℤ) (j : ZMod 3) : shift n (w2 j) = w2 (j + (n : ZMod 3)) := by
  ext i; simp [shift, w2, sub_eq_iff_eq_add]
lemma shift_one_k (n : ℤ) : shift n (fun _ => (1 : ZMod 2)) = (fun _ => 1) := rfl

noncomputable def E0 : S := idem 0
noncomputable def E1 : S := ∑ j : ZMod 3, idem (w1 j)
noncomputable def E2 : S := ∑ j : ZMod 3, idem (w2 j)
noncomputable def E3 : S := idem (fun _ => 1)

lemma sum_E : E0 + E1 + E2 + E3 = 1 := by
  have huniv : (Finset.univ : Finset K) =
      ({0, w1 0, w1 1, w1 2, w2 0, w2 1, w2 2, (fun _ => 1)} : Finset K) := by decide
  have hall : E0 + E1 + E2 + E3 = ∑ u : K, idem u := by
    rw [huniv]
    have h1 : E1 = idem (w1 0) + idem (w1 1) + idem (w1 2) := by
      change ∑ j : Fin 3, idem (w1 j) = _; rw [Fin.sum_univ_three]; rfl
    have h2 : E2 = idem (w2 0) + idem (w2 1) + idem (w2 2) := by
      change ∑ j : Fin 3, idem (w2 j) = _; rw [Fin.sum_univ_three]; rfl
    rw [E0, E3, h1, h2]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; abel
  rw [hall]; apply MonoidAlgebra.coeff_injective; ext g
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hn : g.n = 0
  · simp only [idem_coeff, hn, ↓reduceIte]
    rw [show (∑ u : K, chi u g.k / 8) = (∑ u : K, chi g.k u) / 8 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u _ => by rw [chi_comm], sum_chi]
    by_cases hk : g.k = 0
    · rw [show g = 1 from G.ext hk hn]; simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
    · have hg : g ≠ 1 := fun h => hk (by simpa using congrArg G.k h)
      simp [hk, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hg]
  · simp only [idem_coeff, hn, ↓reduceIte, Finset.sum_const_zero]
    have hg : g ≠ 1 := fun h => hn (by simpa using congrArg G.n h)
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hg]

lemma E_central_of_single {E : S} (h : ∀ g : G, MonoidAlgebra.single g 1 * E = E * MonoidAlgebra.single g 1)
    (x : S) : x * E = E * x := by
  rw [← MonoidAlgebra.sum_coeff_single x]; unfold Finsupp.sum; rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show MonoidAlgebra.single g (x.coeff g) = x.coeff g • MonoidAlgebra.single g 1 by
      simp [MonoidAlgebra.smul_single], Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h g]

lemma E0_central (x : S) : x * E0 = E0 * x :=
  E_central_of_single (fun g => by simp [E0, single_mul_idem]) x
lemma E3_central (x : S) : x * E3 = E3 * x :=
  E_central_of_single (fun g => by simp [E3, single_mul_idem, shift_one_k]) x
lemma E1_central (x : S) : x * E1 = E1 * x := E_central_of_single (fun g => by
  simp only [E1, Finset.mul_sum, Finset.sum_mul, single_mul_idem, shift_w1]
  exact Fintype.sum_equiv (Equiv.addRight (g.n : ZMod 3)) _ _ fun _ => rfl) x
lemma E2_central (x : S) : x * E2 = E2 * x := E_central_of_single (fun g => by
  simp only [E2, Finset.mul_sum, Finset.sum_mul, single_mul_idem, shift_w2]
  exact Fintype.sum_equiv (Equiv.addRight (g.n : ZMod 3)) _ _ fun _ => rfl) x

lemma E0_mul_E1 : E0 * E1 = 0 := by
  simp [E0, E1, Finset.mul_sum, idem_mul_idem, show ∀ j : ZMod 3, (0 : K) ≠ w1 j by decide]
lemma E0_mul_E2 : E0 * E2 = 0 := by
  simp [E0, E2, Finset.mul_sum, idem_mul_idem, show ∀ j : ZMod 3, (0 : K) ≠ w2 j by decide]
lemma E0_mul_E3 : E0 * E3 = 0 := by
  simp [E0, E3, idem_mul_idem, show (0 : K) ≠ (fun _ => 1) by decide]
lemma E1_mul_E2 : E1 * E2 = 0 := by
  simp [E1, E2, Finset.sum_mul, Finset.mul_sum, idem_mul_idem,
    show ∀ i j : ZMod 3, w1 i ≠ w2 j by decide]
lemma E1_mul_E3 : E1 * E3 = 0 := by
  simp [E1, E3, Finset.sum_mul, idem_mul_idem, show ∀ j : ZMod 3, w1 j ≠ (fun _ => 1) by decide]
lemma E2_mul_E3 : E2 * E3 = 0 := by
  simp [E2, E3, Finset.sum_mul, idem_mul_idem, show ∀ j : ZMod 3, w2 j ≠ (fun _ => 1) by decide]

/-- Scalar and matrix representations `Φ0, Φ3 : Q[G] →+* L` and `Φ1, Φ2 : Q[G] →+* M₃(L)`. -/
noncomputable def scalarRep (u : K) (hu : ∀ n : ℤ, shift n u = u) : S →+* L :=
  (MonoidAlgebra.lift ℚ L G
    { toFun := fun g => AddMonoidAlgebra.single g.n (chi u g.k)
      map_one' := by rw [G.one_n, G.one_k, chi_zero_right, AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        simp only [G.mul_k, G.mul_n, AddMonoidAlgebra.single_mul_single]
        rw [chi_add_right, chi_shift, hu (-a.n)] }).toRingHom

noncomputable def matRepHom (w : ZMod 3 → K) (hw : ∀ n j, shift n (w j) = w (j + (n : ZMod 3))) :
    G →* Matrix (ZMod 3) (ZMod 3) L where
  toFun g := Matrix.of fun i j =>
    if i = j + (g.n : ZMod 3) then AddMonoidAlgebra.single g.n (chi (w i) g.k) else 0
  map_one' := Matrix.ext fun i j => by
    simp only [Matrix.of_apply, G.one_n, G.one_k, Int.cast_zero, add_zero, chi_zero_right,
      Matrix.one_apply, AddMonoidAlgebra.one_def]
  map_mul' a b := Matrix.ext fun i l => by
    simp only [Matrix.mul_apply, Matrix.of_apply, G.mul_k, G.mul_n]
    rw [Finset.sum_eq_single (i - (a.n : ZMod 3))]
    · have ha : i = i - (a.n : ZMod 3) + (a.n : ZMod 3) := by ring
      rw [if_pos ha]
      have hcond : (i - (a.n : ZMod 3) = l + (b.n : ZMod 3)) ↔
          (i = l + ((a.n + b.n : ℤ) : ZMod 3)) := by
        push_cast; constructor <;> intro h <;> linear_combination h
      by_cases hb : i - (a.n : ZMod 3) = l + (b.n : ZMod 3)
      · rw [if_pos hb, if_pos (hcond.mp hb), AddMonoidAlgebra.single_mul_single]
        congr 1; rw [chi_add_right, chi_shift, hw (-a.n) i]; simp [sub_eq_add_neg]
      · rw [if_neg hb, if_neg (mt hcond.mpr hb), mul_zero]
    · intro j _ hj; simp [show i ≠ j + (a.n : ZMod 3) from fun h => hj (by linear_combination -h)]
    · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def matRep (w : ZMod 3 → K) (hw : ∀ n j, shift n (w j) = w (j + (n : ZMod 3))) :
    S →+* Matrix (ZMod 3) (ZMod 3) L :=
  (MonoidAlgebra.lift ℚ (Matrix (ZMod 3) (ZMod 3) L) G (matRepHom w hw)).toRingHom

noncomputable def Φ2 : S →+* Matrix (ZMod 3) (ZMod 3) L := matRep w2 shift_w2

lemma sum_filter_eq_sum_K (x : S) (n : ℤ) (f : K → ℚ) :
    ∑ g ∈ x.coeff.support, (if g.n = n then f g.k * x.coeff g else 0) =
      ∑ k : K, f k * x.coeff ⟨k, n⟩ := by
  rw [← Finset.sum_filter]
  have hsub : x.coeff.support.filter (fun g => g.n = n) ⊆
      (Finset.univ : Finset K).image (fun k => (⟨k, n⟩ : G)) := fun g hg => by
    simp only [Finset.mem_filter] at hg
    exact Finset.mem_image.mpr ⟨g.k, Finset.mem_univ _, G.ext rfl hg.2.symm⟩
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_image fun a _ b _ h => congrArg G.k h
  · intro g hg hnot
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg
    have h0 : x.coeff ⟨k, n⟩ = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩)
    simp [h0]

lemma scalarRep_idem (u v : K) (hu : ∀ n : ℤ, shift n u = u) :
    scalarRep u hu (idem v) = if u = v then 1 else 0 := by
  unfold idem; rw [map_sum]
  have hterm : ∀ k : K, scalarRep u hu (MonoidAlgebra.single (⟨k, 0⟩ : G) (chi v k / 8)) =
      AddMonoidAlgebra.single (0 : ℤ) ((chi v k / 8) * chi u k) := fun k => by
    simp only [scalarRep, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_single,
      MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidAlgebra.smul_single, smul_eq_mul]
  simp_rw [hterm]
  have hsum : (∑ k : K, AddMonoidAlgebra.single (0 : ℤ) (chi v k / 8 * chi u k)) =
      AddMonoidAlgebra.single (0 : ℤ) (∑ k : K, chi v k / 8 * chi u k) :=
    (map_sum (AddMonoidAlgebra.singleAddHom (0 : ℤ)) _ _).symm
  rw [hsum, show (∑ k : K, chi v k / 8 * chi u k) = (∑ k : K, chi u k * chi v k) / 8 by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring, sum_chi_mul_chi]
  split_ifs
  · norm_num
  · simp

lemma matRep_idem (w : ZMod 3 → K) (hw : ∀ n j, shift n (w j) = w (j + (n : ZMod 3))) (v : K) :
    matRep w hw (idem v) = Matrix.of fun i j => if i = j ∧ w i = v then (1 : L) else 0 := by
  unfold idem; rw [map_sum]; refine Matrix.ext fun i j => ?_
  rw [Matrix.sum_apply, Matrix.of_apply]
  have hterm : ∀ k : K, (matRep w hw (MonoidAlgebra.single (⟨k, 0⟩ : G) (chi v k / 8))) i j =
      if i = j then AddMonoidAlgebra.single (0 : ℤ) ((chi v k / 8) * chi (w i) k) else 0 := fun k => by
    simp only [matRep, matRepHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.smul_apply, Matrix.of_apply, Int.cast_zero, add_zero]
    split_ifs
    · rw [AddMonoidAlgebra.smul_single, smul_eq_mul]
    · simp
  simp_rw [hterm]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, true_and]
    have hsum : (∑ k : K, AddMonoidAlgebra.single (0 : ℤ) (chi v k / 8 * chi (w j) k)) =
        AddMonoidAlgebra.single (0 : ℤ) (∑ k : K, chi v k / 8 * chi (w j) k) :=
      (map_sum (AddMonoidAlgebra.singleAddHom (0 : ℤ)) _ _).symm
    rw [hsum, show (∑ k : K, chi v k / 8 * chi (w j) k) = (∑ k : K, chi (w j) k * chi v k) / 8 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring, sum_chi_mul_chi]
    split_ifs
    · norm_num
    · simp
  · simp [hij]

lemma matRep_E_eq_one (w : ZMod 3 → K) (hw : ∀ n j, shift n (w j) = w (j + (n : ZMod 3)))
    (hinj : Function.Injective w) : matRep w hw (∑ j : ZMod 3, idem (w j)) = 1 := by
  simp only [map_sum, matRep_idem]; refine Matrix.ext fun i j => ?_
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [show w i ≠ w b from fun h => hb (hinj h).symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hij]

lemma scalarRep_ker_iff (u : K) (hu : ∀ n : ℤ, shift n u = u) (x : S) :
    scalarRep u hu x = 0 ↔ idem u * x = 0 := by
  constructor
  · intro hx; apply MonoidAlgebra.coeff_injective; ext g; rw [idem_mul_coeff]
    have hval : (scalarRep u hu x).coeff g.n = ∑ k : K, chi u k * x.coeff ⟨k, g.n⟩ := by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
      unfold Finsupp.sum; rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [← sum_filter_eq_sum_K]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [scalarRep, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_single,
        MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> ring
    rw [← hval, hx]; simp
  · intro hx
    calc scalarRep u hu x = scalarRep u hu (idem u) * scalarRep u hu x := by simp [scalarRep_idem]
      _ = scalarRep u hu (idem u * x) := (map_mul _ _ _).symm
      _ = 0 := by rw [hx, map_zero]

lemma matRep_ker_iff (w : ZMod 3 → K) (hw : ∀ n j, shift n (w j) = w (j + (n : ZMod 3)))
    (hinj : Function.Injective w) (x : S) :
    matRep w hw x = 0 ↔ (∑ j : ZMod 3, idem (w j)) * x = 0 := by
  constructor
  · intro hx; apply MonoidAlgebra.coeff_injective; ext g
    simp only [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, idem_mul_coeff,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hval : ((matRep w hw x) i (i - (g.n : ZMod 3))).coeff g.n =
        ∑ k : K, chi (w i) k * x.coeff ⟨k, g.n⟩ := by
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
      unfold Finsupp.sum; rw [map_sum, Matrix.sum_apply, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply, ← sum_filter_eq_sum_K]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [matRep, matRepHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, Matrix.of_apply]
      by_cases han : a.n = g.n
      · rw [han, if_pos (by ring), if_pos rfl, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_comm]
      · rw [if_neg han]; split_ifs
        · rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single,
            Finsupp.single_eq_of_ne (Ne.symm han), smul_zero]
        · simp
    rw [← hval, hx]; simp
  · intro hx
    calc matRep w hw x = matRep w hw (∑ j : ZMod 3, idem (w j)) * matRep w hw x := by
          rw [matRep_E_eq_one w hw hinj, one_mul]
      _ = matRep w hw ((∑ j : ZMod 3, idem (w j)) * x) := (map_mul _ _ _).symm
      _ = 0 := by rw [hx, map_zero]

lemma isTwoSidedIdeal_ker {A B : Type} [Ring A] [Ring B] (f : A →+* B) :
    IsTwoSidedIdeal {a : A | f a = 0} :=
  ⟨map_zero f,
   fun a ha b hb => by change f (a + b) = 0; rw [map_add, ha, hb, add_zero],
   fun a ha => by change f (-a) = 0; rw [map_neg, ha, neg_zero],
   fun r a ha => by change f (r * a) = 0; rw [map_mul, ha, mul_zero],
   fun a ha r => by change f (a * r) = 0; rw [map_mul, ha, zero_mul]⟩

lemma isPrimeIdeal_scalarRep (u : K) (hu : ∀ n : ℤ, shift n u = u) :
    IsPrimeIdeal {x : S | scalarRep u hu x = 0} :=
  ⟨isTwoSidedIdeal_ker _, by simp, fun a b hab =>
    mul_eq_zero.mp (by simpa [map_mul] using hab 1)⟩

lemma isPrimeIdeal_matRep (w : ZMod 3 → K) (hw : ∀ n j, shift n (w j) = w (j + (n : ZMod 3)))
    (hinj : Function.Injective w) : IsPrimeIdeal {x : S | matRep w hw x = 0} := by
  refine ⟨isTwoSidedIdeal_ker _, by simp, fun a b hab => ?_⟩
  by_contra h; push Not at h; obtain ⟨ha, hb⟩ := h
  obtain ⟨i, j, hij⟩ : ∃ i j, (matRep w hw a) i j ≠ 0 := by
    by_contra h0; push Not at h0; exact ha (Matrix.ext fun i j => h0 i j)
  obtain ⟨k, l, hkl⟩ : ∃ k l, (matRep w hw b) k l ≠ 0 := by
    by_contra h0; push Not at h0; exact hb (Matrix.ext fun k l => h0 k l)
  let m : ℤ := ((j - k).val : ℤ)
  let r : S := idem (w j) * MonoidAlgebra.single (⟨0, m⟩ : G) 1
  have hr : matRep w hw r = Matrix.of fun p q =>
      if p = j ∧ q = k then AddMonoidAlgebra.single m (1 : ℚ) else 0 := by
    rw [map_mul, matRep_idem]; refine Matrix.ext fun p q => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, matRep, matRepHom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      one_smul, chi_zero_right]
    rw [Finset.sum_eq_single p]
    · by_cases hp : p = j
      · rw [hp, if_pos ⟨rfl, rfl⟩, one_mul]
        have hm : (m : ZMod 3) = j - k := by simp [m]
        have hcond : (j = q + (m : ZMod 3)) ↔ q = k := by
          rw [hm]; constructor <;> intro h
          · linear_combination -h
          · rw [h]; ring
        by_cases hq : q = k
        · rw [if_pos (hcond.mpr hq), if_pos ⟨rfl, hq⟩]
        · rw [if_neg (mt hcond.mp hq), if_neg (by simp [hq])]
      · rw [if_neg (by simp [show w p ≠ w j from fun h => hp (hinj h)]), zero_mul, if_neg (by simp [hp])]
    · intro t _ ht; rw [if_neg (by simp [ht.symm]), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hzero : (matRep w hw (a * r * b)) i l = 0 := by simpa using congrFun (congrFun (hab r) i) l
  rw [map_mul, map_mul, hr] at hzero
  have hcalc : ((matRep w hw a * (Matrix.of fun p q =>
      if p = j ∧ q = k then AddMonoidAlgebra.single m (1 : ℚ) else 0)) * matRep w hw b) i l =
      (matRep w hw a) i j * AddMonoidAlgebra.single m (1 : ℚ) * (matRep w hw b) k l := by
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · congr 1; rw [Finset.sum_eq_single j]
      · simp
      · intro p _ hp; simp [hp]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro q _ hq
      rw [Finset.sum_eq_zero fun p _ => by simp [hq], zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hcalc] at hzero
  have hm_ne : (AddMonoidAlgebra.single m (1 : ℚ) : L) ≠ 0 :=
    AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  rcases mul_eq_zero.mp hzero with h1 | h2
  · rcases mul_eq_zero.mp h1 with h1a | h1b
    · exact hij h1a
    · exact hm_ne h1b
  · exact hkl h2

lemma w1_inj : Function.Injective w1 := by decide
lemma w2_inj : Function.Injective w2 := by decide

def Ksub : Subgroup G where
  carrier := {g : G | g.n = 0}
  mul_mem' {a b} ha hb := by change a.n = 0 at ha; change b.n = 0 at hb; change a.n + b.n = 0; omega
  one_mem' := rfl
  inv_mem' {a} ha := by change a.n = 0 at ha; change -a.n = 0; omega

instance : Finite Ksub :=
  Finite.of_injective (fun g : Ksub => g.1.k) fun a b h => Subtype.ext (G.ext h (a.2.trans b.2.symm))

lemma idem_mem_Ksub (u : K) : idem u ∈ cpG.subring Ksub :=
  mem_subring_iff.mpr fun g hg => by
    by_contra hne
    have hgn : g.n ≠ 0 := hne
    exact Finsupp.mem_support_iff.mp hg (by rw [idem_coeff, if_neg hgn])

lemma controlled_of_idem {E : S} {P Q : Set S} (hP : IsMinimalPrimeIdeal P) (hQ : IsPrimeIdeal Q)
    (hcent : ∀ x, x * E = E * x) (hEmem : E ∈ cpG.subring Ksub) (h1E : 1 - E ∈ P)
    (hker : ∀ x, x ∈ Q ↔ E * x = 0) :
    (Ideal.span (P ∩ (cpG.subring Ksub : Set S)) : Set S) = P := by
  have hQsub : Q ⊆ P := fun x hx => by
    rw [show x = (1 - E) * x by rw [sub_mul, one_mul, (hker x).mp hx, sub_zero]]
    exact hP.1.1.2.2.2.2 _ h1E x
  have hQP : Q = P := hP.2 Q hQ hQsub
  subst hQP
  let IQ : Ideal S :=
    { carrier := Q, add_mem' := fun ha hb => hQ.1.2.1 _ ha _ hb,
      zero_mem' := hQ.1.1, smul_mem' := fun r _ ha => hQ.1.2.2.2.1 r _ ha }
  have hle : Ideal.span (Q ∩ (cpG.subring Ksub : Set S)) ≤ IQ :=
    Ideal.span_le.mpr Set.inter_subset_left
  refine Set.Subset.antisymm (fun x hx => hle hx) fun x hx => ?_
  rw [show x = x * (1 - E) by rw [mul_sub, mul_one, hcent, (hker x).mp hx, sub_zero]]
  exact Ideal.mul_mem_left _ x (Ideal.subset_span ⟨h1E, Subring.sub_mem _ (Subring.one_mem _) hEmem⟩)

lemma all_minimal_primes_controlled (P : Set S) (hP : IsMinimalPrimeIdeal P) :
    ∃ H : Subgroup G, Finite H ∧ (Ideal.span (P ∩ (cpG.subring H : Set S)) : Set S) = P := by
  refine ⟨Ksub, inferInstance, ?_⟩
  have h1 : E0 + E1 + E2 + E3 ∉ P := by rw [sum_E]; exact hP.1.2.1
  have hcases : E0 ∉ P ∨ E1 ∉ P ∨ E2 ∉ P ∨ E3 ∉ P := by
    by_contra hall; push Not at hall
    exact h1 (hP.1.1.2.1 _ (hP.1.1.2.1 _ (hP.1.1.2.1 _ hall.1 _ hall.2.1) _ hall.2.2.1) _ hall.2.2.2)
  have kill : ∀ {A B : S}, A * B = 0 → (∀ x, x * B = B * x) → B ∉ P → A ∈ P := fun hAB hcent hB =>
    (hP.1.2.2 _ _ fun r => by
      rw [mul_assoc, hcent r, ← mul_assoc, hAB, zero_mul]; exact hP.1.1.1).resolve_right hB
  rcases hcases with h0 | h1' | h2 | h3
  · refine controlled_of_idem hP (isPrimeIdeal_scalarRep 0 shift_zero_vec) E0_central
      (idem_mem_Ksub 0) ?_ (scalarRep_ker_iff 0 shift_zero_vec)
    rw [show 1 - E0 = E1 + E2 + E3 by rw [← sum_E]; abel]
    exact hP.1.1.2.1 _ (hP.1.1.2.1 _ (kill (by rw [E0_central, E0_mul_E1]) E0_central h0) _
      (kill (by rw [E0_central, E0_mul_E2]) E0_central h0)) _
      (kill (by rw [E0_central, E0_mul_E3]) E0_central h0)
  · refine controlled_of_idem hP (isPrimeIdeal_matRep w1 shift_w1 w1_inj) E1_central
      (Subring.sum_mem _ fun j _ => idem_mem_Ksub (w1 j)) ?_ (matRep_ker_iff w1 shift_w1 w1_inj)
    rw [show 1 - E1 = E0 + E2 + E3 by rw [← sum_E]; abel]
    exact hP.1.1.2.1 _ (hP.1.1.2.1 _ (kill E0_mul_E1 E1_central h1') _
      (kill (by rw [E1_central, E1_mul_E2]) E1_central h1')) _
      (kill (by rw [E1_central, E1_mul_E3]) E1_central h1')
  · refine controlled_of_idem hP (isPrimeIdeal_matRep w2 shift_w2 w2_inj) E2_central
      (Subring.sum_mem _ fun j _ => idem_mem_Ksub (w2 j)) ?_ (matRep_ker_iff w2 shift_w2 w2_inj)
    rw [show 1 - E2 = E0 + E1 + E3 by rw [← sum_E]; abel]
    exact hP.1.1.2.1 _ (hP.1.1.2.1 _ (kill E0_mul_E2 E2_central h2) _
      (kill E1_mul_E2 E2_central h2)) _ (kill (by rw [E2_central, E2_mul_E3]) E2_central h2)
  · refine controlled_of_idem hP (isPrimeIdeal_scalarRep (fun _ => 1) shift_one_k) E3_central
      (idem_mem_Ksub (fun _ => 1)) ?_ (scalarRep_ker_iff (fun _ => 1) shift_one_k)
    rw [show 1 - E3 = E0 + E1 + E2 by rw [← sum_E]; abel]
    exact hP.1.1.2.1 _ (hP.1.1.2.1 _ (kill E0_mul_E3 E3_central h3) _
      (kill E1_mul_E3 E3_central h3)) _ (kill E2_mul_E3 E3_central h3)

lemma isMinimalPrime_Φ2 : IsMinimalPrimeIdeal {x : S | Φ2 x = 0} := by
  refine ⟨isPrimeIdeal_matRep w2 shift_w2 w2_inj, fun Q hQ hQP => Set.Subset.antisymm hQP fun x hx => ?_⟩
  have hE2 : E2 ∉ Q := fun h => by
    have h0 : Φ2 E2 = 0 := hQP h
    rw [Φ2, E2, matRep_E_eq_one w2 shift_w2 w2_inj] at h0
    exact one_ne_zero h0
  have hx2 : E2 * x = 0 := (matRep_ker_iff w2 shift_w2 w2_inj x).mp hx
  exact (hQ.2.2 x E2 fun r => by
    rw [mul_assoc, E2_central r, ← mul_assoc, E2_central x, hx2, zero_mul]
    exact hQ.1.1).resolve_right hE2

noncomputable def aug : S →+* ℚ := (MonoidAlgebra.lift ℚ ℚ G 1).toRingHom

lemma aug_E0 : aug E0 = 1 := by
  unfold E0 idem; rw [map_sum]; simp [aug, MonoidAlgebra.lift_single]

lemma finite_subgroup_n_eq_zero (H : Subgroup G) [Finite H] {h : G} (hh : h ∈ H) : h.n = 0 := by
  obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨h, hh⟩ : H))
  have h1 : h ^ m = 1 := by simpa using congrArg Subtype.val hm
  have hn : (h ^ m).n = 0 := by rw [h1]; rfl
  rw [G.pow_n] at hn
  exact (mul_eq_zero.mp hn).resolve_left (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hmpos))

lemma subring_comm_of_finite (H : Subgroup G) [Finite H] (a b : cpG.subring H) : a * b = b * a := by
  apply Subtype.ext; change a.1 * b.1 = b.1 * a.1
  rw [← MonoidAlgebra.sum_coeff_single a.1, ← MonoidAlgebra.sum_coeff_single b.1]; unfold Finsupp.sum
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g₁ hg₁ => Finset.sum_congr rfl fun g₂ hg₂ => ?_
  have h1 := finite_subgroup_n_eq_zero H (mem_subring_iff.mp a.2 g₁ hg₁)
  have h2 := finite_subgroup_n_eq_zero H (mem_subring_iff.mp b.2 g₂ hg₂)
  simp only [MonoidAlgebra.single_mul_single]
  rw [show g₁ * g₂ = g₂ * g₁ from G.ext (by simp [h1, h2, add_comm]) (by simp [h1, h2]), mul_comm]

lemma Φ2_one_add_single_diag (h : G) (hn : h.n = 0) (i : ZMod 3) :
    (Φ2 (1 + MonoidAlgebra.single h 1) i i).coeff 0 = 1 + chi (w2 i) h.k := by
  rw [map_add, map_one, Matrix.add_apply, Matrix.one_apply_eq, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  congr 1
  have hs : Φ2 (MonoidAlgebra.single h 1) = matRepHom w2 shift_w2 h := by
    simp [Φ2, matRep, MonoidAlgebra.lift_single]
  rw [hs]
  simp [matRepHom, hn]

lemma Φ2_not_generated_by_finite_prime :
    ¬ ∃ H : Subgroup G, Finite H ∧
      ∃ Q : Set (cpG.subring H), IsMinimalPrimeIdeal Q ∧
        (Ideal.span (Subtype.val '' Q) : Set S) = {x : S | Φ2 x = 0} := by
  rintro ⟨H, hHfin, Q, hQ, hspan⟩
  have : Finite H := hHfin
  have hQsub : ∀ q ∈ Q, Φ2 q.1 = 0 := fun q hq => by
    have hmem : q.1 ∈ (Ideal.span (Subtype.val '' Q) : Set S) := Ideal.subset_span ⟨q, hq, rfl⟩
    rwa [hspan] at hmem
  let mkC : ℚ → cpG.subring H := fun r => ⟨cpG.coeff r, Subring.subset_closure (Or.inl ⟨r, rfl⟩)⟩
  let mkU : ∀ h, h ∈ H → cpG.subring H := fun h hh =>
    ⟨MonoidAlgebra.single h 1, Subring.subset_closure (Or.inr ⟨⟨h, hh⟩, rfl⟩)⟩
  have h1_sub : ∀ h (hh : h ∈ H), 1 - mkU h hh ∈ Q := by
    intro h hh
    have hn := finite_subgroup_n_eq_zero H hh
    have hh2 : h * h = 1 := G.ext (by simp [hn, k_add_self]) (by simp [hn])
    have hu2 : (1 - mkU h hh) * (1 + mkU h hh) = 0 := by
      apply Subtype.ext
      change (1 - MonoidAlgebra.single h 1) * (1 + MonoidAlgebra.single h 1) = (0 : S)
      rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, MonoidAlgebra.single_mul_single, hh2,
        mul_one, ← MonoidAlgebra.one_def]
      abel
    rcases hQ.1.2.2 (1 - mkU h hh) (1 + mkU h hh) (fun r => by
      rw [subring_comm_of_finite H _ r, mul_assoc, hu2, mul_zero]; exact hQ.1.1.1) with hm | hp
    · exact hm
    · exfalso
      have hΦ : Φ2 (1 + MonoidAlgebra.single h 1) = 0 := hQsub (1 + mkU h hh) hp
      have hchi : ∀ i : ZMod 3, chi (w2 i) h.k = -1 := fun i => by
        have h0 : (Φ2 (1 + MonoidAlgebra.single h 1) i i).coeff 0 = 0 := by rw [hΦ]; simp
        rw [Φ2_one_add_single_diag h hn i] at h0; linarith
      have hwsum : w2 0 + w2 1 + w2 2 = 0 := by ext i; fin_cases i <;> decide
      have hprod : chi (w2 0) h.k * chi (w2 1) h.k * chi (w2 2) h.k = 1 := by
        rw [← chi_add_left, ← chi_add_left, hwsum, chi_zero_left]
      rw [hchi 0, hchi 1, hchi 2] at hprod; norm_num at hprod
  have hQaug : ∀ q ∈ Q, aug q.1 = 0 := by
    intro q hq
    have hsup := mem_subring_iff.mp q.2
    have hsumQ : (∑ g ∈ q.1.coeff.support.attach,
        mkC (q.1.coeff g.1) * (1 - mkU g.1 (hsup g.1 g.2))) ∈ Q := by
      have : ∀ s : Finset {g // g ∈ q.1.coeff.support},
          (∑ g ∈ s, mkC (q.1.coeff g.1) * (1 - mkU g.1 (hsup g.1 g.2))) ∈ Q := fun s => by
        induction s using Finset.cons_induction with
        | empty => simp [hQ.1.1.1]
        | cons a s has ih =>
          rw [Finset.sum_cons]
          exact hQ.1.1.2.1 _ (hQ.1.1.2.2.2.1 _ _ (h1_sub a.1 (hsup a.1 a.2))) _ ih
      exact this _
    have hdiff : mkC (aug q.1) - q =
        ∑ g ∈ q.1.coeff.support.attach, mkC (q.1.coeff g.1) * (1 - mkU g.1 (hsup g.1 g.2)) := by
      apply Subtype.ext; push_cast; dsimp only [mkC, mkU]
      have haug : aug q.1 = ∑ g ∈ q.1.coeff.support, q.1.coeff g := by
        conv_lhs => rw [← MonoidAlgebra.sum_coeff_single q.1]
        unfold Finsupp.sum; rw [map_sum]
        exact Finset.sum_congr rfl fun g _ => by simp [aug, MonoidAlgebra.lift_single]
      rw [haug, map_sum, ← Finset.sum_attach q.1.coeff.support]
      conv_lhs => arg 2; rw [← MonoidAlgebra.sum_coeff_single q.1]
      unfold Finsupp.sum; rw [← Finset.sum_attach q.1.coeff.support, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      change MonoidAlgebra.single 1 (q.1.coeff g.1) - MonoidAlgebra.single g.1 (q.1.coeff g.1) =
        MonoidAlgebra.single 1 (q.1.coeff g.1) * (1 - MonoidAlgebra.single g.1 1)
      rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    have hcmem : mkC (aug q.1) ∈ Q := by
      rw [show mkC (aug q.1) = q + (mkC (aug q.1) - q) by abel]
      exact hQ.1.1.2.1 _ hq _ (hdiff ▸ hsumQ)
    by_contra hne
    have h1Q : (1 : cpG.subring H) ∈ Q := by
      have hmul := hQ.1.1.2.2.2.1 (mkC (aug q.1)⁻¹) _ hcmem
      rwa [show mkC (aug q.1)⁻¹ * mkC (aug q.1) = 1 from Subtype.ext (by
        change cpG.coeff (aug q.1)⁻¹ * cpG.coeff (aug q.1) = 1
        rw [← map_mul, inv_mul_cancel₀ hne, map_one])] at hmul
    exact hQ.1.2.1 h1Q
  have hle : Ideal.span (Subtype.val '' Q) ≤
      { carrier := {x : S | aug x = 0},
        add_mem' := fun {a b} ha hb => by show aug (a + b) = 0; rw [map_add, ha, hb, add_zero],
        zero_mem' := map_zero aug,
        smul_mem' := fun r {x} hx => by show aug (r * x) = 0; rw [map_mul, hx, mul_zero] } :=
    Ideal.span_le.mpr (by rintro _ ⟨q, hq, rfl⟩; exact hQaug q hq)
  have hE0 : E0 ∈ (Ideal.span (Subtype.val '' Q) : Set S) := by
    rw [hspan]; change Φ2 E0 = 0
    rw [Φ2, matRep_ker_iff w2 shift_w2 w2_inj]
    change E2 * E0 = 0; rw [← E2_central, E0_mul_E2]
  have h0 : aug E0 = 0 := hle hE0
  rw [aug_E0] at h0; exact one_ne_zero h0

end OMA.P125213

open OMA.P125213 OMA.S_mo_125213 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125213.main) := by
  intro h
  exact Φ2_not_generated_by_finite_prime
    (h ℚ G S cpG G_isFGAbelianByFinite all_minimal_primes_controlled
      {x : S | Φ2 x = 0} isMinimalPrime_Φ2)
