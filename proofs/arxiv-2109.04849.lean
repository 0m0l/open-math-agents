import OMAStatements.S_arxiv_2109_04849
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2109_04849

section ungraded
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
  {N : Module.End R V} {m : ℕ} {n : ℤ} {W W' : ℤ → Submodule R V}

lemma cast_mem {i j : ℤ} {x : V} (h : x ∈ W i) (e : i = j) : x ∈ W j := e ▸ h

lemma pow_mem' (h : IsWeightFilt N m n W) (r : ℕ) :
    ∀ i : ℤ, ∀ v ∈ W i, (N ^ r) v ∈ W (i - 2 * r) := by
  induction r with
  | zero => intro i v hv; exact cast_mem (by simpa using hv) (by simp)
  | succ r ih =>
    intro i v hv
    rw [pow_succ', Module.End.mul_apply]
    exact cast_mem (h.2.2.2.1 _ _ (ih i v hv)) (by push_cast; ring)

lemma surj (h : IsWeightFilt N m n W) (d : ℕ) : ∀ r : ℕ, 1 ≤ r → m + 1 ≤ r + d →
    ∀ u ∈ W (n - r), ∃ v ∈ W (n + r), (N ^ r) v = u := by
  induction d with
  | zero =>
    intro r _ hd u hu
    rw [h.2.1 (n - r) (by omega)] at hu
    exact ⟨0, zero_mem _, by simpa using ((Submodule.mem_bot R).1 hu).symm⟩
  | succ d ih =>
    intro r hr hd u hu
    obtain ⟨v, hv, hvu⟩ := (h.2.2.2.2 r hr).1 u hu
    obtain ⟨w, hw, hwu⟩ := ih (r + 1) (by omega) (by omega) _
      (cast_mem hvu (by push_cast; ring))
    refine ⟨v - N w, sub_mem hv (h.1 ?_ (h.2.2.2.1 _ _ hw)), ?_⟩
    · push_cast; omega
    · rw [pow_succ, Module.End.mul_apply] at hwu
      rw [map_sub, hwu]; abel

lemma ker_mem (h : IsWeightFilt N m n W) (j : ℕ) (x : V) (hx : (N ^ (j + 1)) x = 0) (d : ℕ) :
    x ∈ W (n + j + d) → x ∈ W (n + j) := by
  induction d with
  | zero => intro h; exact cast_mem h (by simp)
  | succ d ih =>
    intro hd
    apply ih
    refine cast_mem ((h.2.2.2.2 (j + d + 1) (by omega)).2 x
      (cast_mem hd (by push_cast; ring)) ?_) (by push_cast; ring)
    rw [show j + d + 1 = d + (j + 1) by ring, pow_add, Module.End.mul_apply, hx, map_zero]
    exact zero_mem _

lemma ker_mem' (h : IsWeightFilt N m n W) (j : ℕ) (x : V) (hx : (N ^ (j + 1)) x = 0) :
    x ∈ W (n + j) := by
  refine ker_mem h j x hx m ?_
  rw [h.2.2.1 _ (by omega)]; trivial

lemma le_pos (h : IsWeightFilt N m n W) (h' : IsWeightFilt N m n W') (d : ℕ) :
    ∀ j : ℕ, m ≤ j + d → W (n + j) ≤ W' (n + j) := by
  induction d with
  | zero => intro j hj; rw [h'.2.2.1 _ (by omega)]; exact le_top
  | succ d ih =>
    intro j hj x hx
    obtain ⟨y, hy, hyx⟩ := surj h (m + 1) (j + 2) (by omega) (by omega) ((N ^ (j + 1)) x)
      (cast_mem (pow_mem' h (j + 1) _ x hx) (by push_cast; ring))
    have h1 : x - N y ∈ W' (n + j) := by
      apply ker_mem' h'
      rw [map_sub, ← hyx, show j + 2 = (j + 1) + 1 by ring, pow_succ N (j + 1),
        Module.End.mul_apply, sub_self]
    have h2 : N y ∈ W' (n + j) :=
      cast_mem (h'.2.2.2.1 _ _ (ih (j + 2) (by omega) hy)) (by push_cast; ring)
    simpa using add_mem h1 h2

lemma le_all (h : IsWeightFilt N m n W) (h' : IsWeightFilt N m n W') (i : ℤ) :
    W i ≤ W' i := by
  rcases le_or_gt n i with hi | hi
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hi)
    obtain rfl : i = n + j := by omega
    exact le_pos h h' m j (by omega)
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hi.le)
    obtain rfl : i = n - j := by omega
    intro x hx
    obtain ⟨y, hy, rfl⟩ := surj h (m + 1) j (by omega) (by omega) x hx
    exact cast_mem (pow_mem' h' j _ y (le_pos h h' m j (by omega) hy)) (by ring)

lemma uniq (h : IsWeightFilt N m n W) (h' : IsWeightFilt N m n W') : W = W' :=
  funext fun i => le_antisymm (le_all h h' i) (le_all h' h i)

lemma ends (h : IsWeightFilt N m n W) (hm : 1 ≤ m) :
    W (n + m - 1) = LinearMap.ker (N ^ m) ∧ W (n - m) = LinearMap.range (N ^ m) := by
  have ht : ∀ v, v ∈ W (n + m) := fun v => by rw [h.2.2.1 _ le_rfl]; trivial
  constructor
  · ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      have := pow_mem' h m _ x hx
      rwa [h.2.1 _ (by omega), Submodule.mem_bot] at this
    · intro hx
      exact (h.2.2.2.2 m hm).2 x (ht x) (by rw [hx]; exact zero_mem _)
  · ext x
    constructor
    · intro hx
      obtain ⟨v, _, hv⟩ := surj h (m + 1) m hm (by omega) x hx
      exact ⟨v, hv⟩
    · rintro ⟨v, rfl⟩
      exact cast_mem (pow_mem' h m _ v (ht v)) (by ring)

end ungraded

section graded
variable {R : Type} [CommRing R] {H : ℤ → Type}
    [∀ k, AddCommGroup (H k)] [∀ k, Module R (H k)]

def tot (L : ∀ k, H k →ₗ[R] H (k + 2)) : Module.End R (∀ k, H k) :=
  LinearMap.pi fun k => (shiftEq (R := R) (by omega : (k - 2) + 2 = k)).toLinearMap ∘ₗ
    L (k - 2) ∘ₗ LinearMap.proj (k - 2)

lemma tot_apply (L : ∀ k, H k →ₗ[R] H (k + 2)) (f : ∀ k, H k) (a b : ℤ) (h : a + 2 = b) :
    tot L f b = shiftEq (R := R) h (L a (f a)) := by
  have key : ∀ c (hc : c + 2 = b),
      shiftEq (R := R) hc (L c (f c)) = shiftEq (R := R) h (L a (f a)) := by
    intro c hc
    obtain rfl : c = a := by omega
    rfl
  exact key (b - 2) (by omega)

lemma shift_fun (f : ∀ k, H k) (a b : ℤ) (h : a = b) : f b = shiftEq (R := R) h (f a) := by
  subst h; rfl

lemma shift_mem (P : ∀ k : ℤ, ℤ → Submodule R (H k)) {a b : ℤ} (h : a = b) (i : ℤ) (x : H a) :
    shiftEq (R := R) h x ∈ P b i ↔ x ∈ P a i := by
  subst h; rfl

lemma tot_pow (L : ∀ k, H k →ₗ[R] H (k + 2)) (f : ∀ k, H k) (k : ℤ) (r : ℕ) :
    ((tot L) ^ r) f (k + 2 * (r : ℤ)) = Lpow H L r k (f k) := by
  induction r with
  | zero => exact shift_fun f _ _ _
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply,
      tot_apply L _ (k + 2 * (r : ℤ)) _ (by push_cast; ring), ih]
    rfl

lemma to_tot {L : ∀ k, H k →ₗ[R] H (k + 2)} {m : ℕ} {n : ℤ}
    {W : ∀ k : ℤ, ℤ → Submodule R (H k)} (h : IsGradedWeightFilt H L m n W) :
    IsWeightFilt (tot L) m n (fun i => Submodule.pi Set.univ (fun k => W k i)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i j hij f hf k hk => h1 k hij (hf k hk), ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    funext k
    have := hf k trivial
    simpa [h2 k i hi] using this
  · intro i hi
    rw [eq_top_iff]
    intro f _ k _
    simp [h3 k i hi]
  · intro i f hf k _
    obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 := ⟨k - 2, by ring⟩
    rw [tot_apply L f a _ rfl]
    exact h4 a i _ (hf a trivial)
  · intro r hr
    constructor
    · intro u hu
      choose v hv hvu using fun k => (h5 r hr k).1 (u (k + 2 * (r : ℤ))) (hu _ trivial)
      refine ⟨v, fun k _ => hv k, fun k _ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a, k = a + 2 * (r : ℤ) := ⟨k - 2 * r, by ring⟩
      have := hvu a
      rw [← tot_pow] at this
      exact this
    · intro v hv hv' k _
      refine (h5 r hr k).2 _ (hv k trivial) ?_
      rw [← tot_pow]
      exact hv' _ trivial

lemma guniq {L : ∀ k, H k →ₗ[R] H (k + 2)} {m : ℕ} {n : ℤ}
    {W W' : ∀ k : ℤ, ℤ → Submodule R (H k)} (h : IsGradedWeightFilt H L m n W)
    (h' : IsGradedWeightFilt H L m n W') (k i : ℤ) : W k i ≤ W' k i := by
  intro x hx
  have := le_all (to_tot h) (to_tot h') i (x := Pi.single k x) (by
    intro j _
    by_cases hj : j = k
    · subst hj; simpa using hx
    · simp [Pi.single_eq_of_ne hj])
  simpa using this k trivial

end graded
end OMA_Helpers

open OMA.S_arxiv_2109_04849 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04849.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R V _ _ _ N m n W W' h h'
    exact ⟨uniq h h', ends h⟩
  · intro R _ H _ _ L m n K P hs hK h1 h2 h3 h4 h5 h6 k l
    have hP : IsGradedWeightFilt H L m n (fun k l => P k (l + k - n)) := by
      refine ⟨fun k i j hij => h1 k (by omega), fun k i hi => h2 _ _ (by omega),
        fun k i hi => h3 _ _ (by omega), ?_, ?_⟩
      · intro k i v hv
        have := h5 k _ v hv
        rwa [show i + k - n = i - 2 + (k + 2) - n by ring] at this
      · intro r hr k
        have e1 : n - (r : ℤ) + (k + 2 * (r : ℤ)) - n = k + r := by ring
        have e2 : n - (r : ℤ) - 1 + (k + 2 * (r : ℤ)) - n = k + r - 1 := by ring
        have e3 : n + (r : ℤ) + k - n = k + r := by ring
        have e4 : n + (r : ℤ) - 1 + k - n = k + r - 1 := by ring
        simp only [e1, e2, e3, e4]
        by_cases hrm : r ≤ m
        · by_cases hk : 0 ≤ k
          · have key : ∀ (a b : ℤ) (ha : a = k) (hb : b = k + 2 * (r : ℤ))
                (hab : a + 2 * (r : ℤ) = b),
                ((∀ u ∈ P b (k + r), ∃ v ∈ P a (k + r),
                  shiftEq (R := R) hab (Lpow H L r a v) - u ∈ P b (k + r - 1)) ∧
                (∀ v ∈ P a (k + r), shiftEq (R := R) hab (Lpow H L r a v) ∈ P b (k + r - 1) →
                  v ∈ P a (k + r - 1))) →
                ((∀ u ∈ P (k + 2 * (r : ℤ)) (k + r), ∃ v ∈ P k (k + r),
                  Lpow H L r k v - u ∈ P (k + 2 * (r : ℤ)) (k + r - 1)) ∧
                (∀ v ∈ P k (k + r), Lpow H L r k v ∈ P (k + 2 * (r : ℤ)) (k + r - 1) →
                  v ∈ P k (k + r - 1))) := by
              intro a b ha hb hab hh
              subst ha
              subst hb
              exact hh
            exact key _ _ (by ring) (by ring) _ (h6 r hr hrm (k + r) (by omega))
          · haveI := hs k (by omega)
            constructor
            · intro u hu
              refine ⟨0, zero_mem _, ?_⟩
              rw [map_zero, zero_sub, ← h4 _ _ (by omega)]
              exact neg_mem hu
            · intro v _ _
              rw [Subsingleton.elim v 0]
              exact zero_mem _
        · constructor
          · intro u hu
            rw [h2 _ _ (by omega), Submodule.mem_bot] at hu
            subst hu
            exact ⟨0, zero_mem _, by simp⟩
          · intro v _ _
            rw [h3 _ _ (by omega)]
            trivial
    exact le_antisymm (guniq hK hP k l) (guniq hP hK k l)
  · intro R V _ _ _ m U h1 h2 k l h
    rcases h with h | h
    · rw [h1 k l h, h1 k (l - 1) (by omega)]
    · rw [h2 k l (by omega), h2 k (l - 1) (by omega)]
