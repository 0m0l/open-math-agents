import OMAStatements.S_mo_393324
import Mathlib

open Filter Topology
open scoped ENNReal

namespace OMA.Aux393324

abbrev Lt := Fin 2 × Bool
abbrev Wd := List Lt
abbrev Red (x : Wd) : Prop := FreeGroup.IsReduced x

noncomputable instance (x : Wd) : Decidable (Red x) := Classical.propDecidable _

def ch (l : Lt) : ℤ := if l.1 = 0 then (if l.2 then 1 else -1) else 0
def chi (x : Wd) : ℤ := (x.map ch).sum

def chi_nil : chi [] = 0 := rfl
def chi_append (x y : Wd) : chi (x ++ y) = chi x + chi y := by simp [chi]
def chi_cons (l : Lt) (y : Wd) : chi (l :: y) = ch l + chi y := by simp [chi]

def red_left {x y : Wd} (h : Red (x ++ y)) : Red x := (List.isChain_append.1 h).1
def red_right {x y : Wd} (h : Red (x ++ y)) : Red y := (List.isChain_append.1 h).2.1

structure QM (nm : Wd → ℝ) (c : ℝ) : Prop where
  cpos : 0 < c
  pos : ∀ x, 0 < nm x
  one : ∀ x, Red x → 1 ≤ nm x
  sub : ∀ x y, nm (x ++ y) ≤ nm x * nm y
  sup : ∀ x y, Red (x ++ y) → c * nm x * nm y ≤ nm (x ++ y)

noncomputable def w (nm : Wd → ℝ) (u s : ℝ) (x : Wd) : ℝ :=
  Real.exp (-u * chi x) * nm x ^ (-s)

noncomputable def wE (nm : Wd → ℝ) (u s : ℝ) (x : Wd) : ℝ≥0∞ :=
  if Red x then ENNReal.ofReal (w nm u s x) else 0

noncomputable def Z (nm : Wd → ℝ) (u s : ℝ) : ℝ≥0∞ := ∑' x, wE nm u s x

def words (n : ℕ) : Finset Wd := Finset.univ.image (fun f : Fin n → Lt => List.ofFn f)

def mem_words {n : ℕ} {x : Wd} : x ∈ words n ↔ x.length = n := by
  constructor
  · intro h
    simp only [words, Finset.mem_image] at h
    obtain ⟨f, -, rfl⟩ := h
    simp
  · rintro rfl
    simp only [words, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨x.get, List.ofFn_get x⟩

noncomputable def Zn (nm : Wd → ℝ) (n : ℕ) (u s : ℝ) : ℝ≥0∞ := ∑ x ∈ words n, wE nm u s x

def Z_eq (nm : Wd → ℝ) (u s : ℝ) : Z nm u s = ∑' n, Zn nm n u s := by
  have h1 : ∀ n, Zn nm n u s = ∑' x : Wd, if x.length = n then wE nm u s x else 0 := by
    intro n
    rw [tsum_eq_sum (s := words n)]
    · exact Finset.sum_congr rfl (fun x hx => by rw [if_pos (mem_words.1 hx)])
    · intro x hx
      rw [if_neg (fun h => hx (mem_words.2 h))]
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single x.length]
  · simp
  · intro n hn; rw [if_neg (fun h => hn h.symm)]

def Zn_eq (nm : Wd → ℝ) (n : ℕ) (u s : ℝ) :
    Zn nm n u s = ∑' x : Wd, if x.length = n then wE nm u s x else 0 := by
  rw [tsum_eq_sum (s := words n)]
  · exact Finset.sum_congr rfl (fun x hx => by rw [if_pos (mem_words.1 hx)])
  · intro x hx
    rw [if_neg (fun h => hx (mem_words.2 h))]

def split (G F1 F2 : Wd → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ x, G x ≠ 0 → ∃ y z, x = y ++ z ∧ G x ≤ B * (F1 y * F2 z)) :
    ∑' x, G x ≤ B * ((∑' x, F1 x) * ∑' x, F2 x) := by
  have h' : ∀ x, ∃ p : Wd × Wd, x = p.1 ++ p.2 ∧ G x ≤ B * (F1 p.1 * F2 p.2) := by
    intro x
    by_cases hx : G x = 0
    · exact ⟨([], x), by simp, by rw [hx]; exact zero_le⟩
    · obtain ⟨y, z, a, b⟩ := h x hx
      exact ⟨(y, z), a, b⟩
  choose φ h1 h2 using h'
  have hi : Function.Injective φ := by
    intro x y hxy
    rw [h1 x, h1 y, hxy]
  calc ∑' x, G x ≤ ∑' x, (fun p : Wd × Wd => B * (F1 p.1 * F2 p.2)) (φ x) :=
        ENNReal.tsum_le_tsum h2
    _ ≤ ∑' p : Wd × Wd, B * (F1 p.1 * F2 p.2) :=
        ENNReal.tsum_comp_le_tsum_of_injective hi _
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod (f := fun a b => F1 a * F2 b)]
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

def geo (g : ℕ → ℝ≥0∞) (B : ℝ≥0∞) (hg : ∀ n m, g (n + m) ≤ B * (g n * g m))
    (hf : ∀ n, g n ≠ ⊤) (L : ℕ) (hL : 1 ≤ L) (hB : B * g L < 1) : ∑' n, g n < ⊤ := by
  have key : ∀ k r, g (r + L * k) ≤ (B * g L) ^ k * g r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have : r + L * (k + 1) = L + (r + L * k) := by ring
      rw [this]
      refine (hg _ _).trans ?_
      calc B * (g L * g (r + L * k)) ≤ B * (g L * ((B * g L) ^ k * g r)) := by gcongr; exact ih r
        _ = _ := by ring
  have : NeZero L := ⟨by omega⟩
  rw [← (Nat.divModEquiv L).symm.tsum_eq]
  calc ∑' p : ℕ × Fin L, g ((Nat.divModEquiv L).symm p)
      ≤ ∑' p : ℕ × Fin L, (B * g L) ^ p.1 * g p.2 := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        have := key p.1 p.2
        simp only [Nat.divModEquiv, Equiv.coe_fn_symm_mk]
        convert this using 2
        ring
    _ = (∑' k, (B * g L) ^ k) * ∑ r : Fin L, g r := by
        rw [ENNReal.tsum_prod (f := fun k (r : Fin L) => (B * g L) ^ k * g r)]
        simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_fintype]
    _ < ⊤ := by
        rw [ENNReal.tsum_geometric]
        refine ENNReal.mul_lt_top ?_ ?_
        · rw [ENNReal.inv_lt_top]; exact tsub_pos_of_lt hB
        · exact ENNReal.sum_lt_top.2 fun i _ => (hf i).lt_top

section
variable {nm : Wd → ℝ} {c : ℝ} (H : QM nm c)
include H

def nmpos (x : Wd) : 0 < nm x := H.pos x

def wpos (u s : ℝ) (x : Wd) : 0 < w nm u s x :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (nmpos H x) _)

def w_up {u s : ℝ} (hs : 0 ≤ s) {x y : Wd} (h : Red (x ++ y)) :
    w nm u s (x ++ y) ≤ c ^ (-s) * (w nm u s x * w nm u s y) := by
  have hx := nmpos H x
  have hy := nmpos H y
  have hc := H.cpos
  have h1 : nm (x ++ y) ^ (-s) ≤ (c * nm x * nm y) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (H.sup x y h) (by linarith)
  rw [Real.mul_rpow (by positivity) hy.le, Real.mul_rpow hc.le hx.le] at h1
  unfold w
  have e : Real.exp (-u * chi (x ++ y)) = Real.exp (-u * chi x) * Real.exp (-u * chi y) := by
    rw [← Real.exp_add, chi_append]; push_cast; ring_nf
  rw [e]
  calc _ ≤ Real.exp (-u * chi x) * Real.exp (-u * chi y) *
      (c ^ (-s) * nm x ^ (-s) * nm y ^ (-s)) := by gcongr
    _ = _ := by ring

def w_dn {u s : ℝ} (hs : 0 ≤ s) (x y : Wd) :
    w nm u s x * w nm u s y ≤ w nm u s (x ++ y) := by
  have hx := nmpos H x
  have hy := nmpos H y
  have h1 : (nm x * nm y) ^ (-s) ≤ nm (x ++ y) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (nmpos H _) (H.sub x y) (by linarith)
  rw [Real.mul_rpow hx.le hy.le] at h1
  unfold w
  have e : Real.exp (-u * chi (x ++ y)) = Real.exp (-u * chi x) * Real.exp (-u * chi y) := by
    rw [← Real.exp_add, chi_append]; push_cast; ring_nf
  rw [e]
  calc _ = Real.exp (-u * chi x) * Real.exp (-u * chi y) *
      (nm x ^ (-s) * nm y ^ (-s)) := by ring
    _ ≤ _ := by gcongr

noncomputable def Bd (c s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (c ^ (-s))

def wE_up {u s : ℝ} (hs : 0 ≤ s) (x y : Wd) :
    wE nm u s (x ++ y) ≤ Bd c s * (wE nm u s x * wE nm u s y) := by
  unfold wE Bd
  by_cases h : Red (x ++ y)
  · rw [if_pos h, if_pos (red_left h), if_pos (red_right h)]
    rw [← ENNReal.ofReal_mul (wpos H u s x).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg H.cpos.le _)]
    exact ENNReal.ofReal_le_ofReal (w_up H hs h)
  · rw [if_neg h]; exact zero_le

def wE_dn {u s : ℝ} (hs : 0 ≤ s) {x y : Wd} (h : Red (x ++ y)) :
    wE nm u s x * wE nm u s y ≤ wE nm u s (x ++ y) := by
  unfold wE
  rw [if_pos h, if_pos (red_left h), if_pos (red_right h),
    ← ENNReal.ofReal_mul (wpos H u s x).le]
  exact ENNReal.ofReal_le_ofReal (w_dn H hs x y)

omit H in
def wE_ne_top (u s : ℝ) (x : Wd) : wE nm u s x ≠ ⊤ := by
  unfold wE; split_ifs <;> simp

omit H in
def Zn_ne_top (n : ℕ) (u s : ℝ) : Zn nm n u s ≠ ⊤ :=
  (ENNReal.sum_lt_top.2 fun x _ => (wE_ne_top u s x).lt_top).ne

def Zn_add {u s : ℝ} (hs : 0 ≤ s) (n m : ℕ) :
    Zn nm (n + m) u s ≤ Bd c s * (Zn nm n u s * Zn nm m u s) := by
  rw [Zn_eq, Zn_eq, Zn_eq]
  refine split _ _ _ _ fun x hx => ?_
  have hl : x.length = n + m := by by_contra h; simp [h] at hx
  refine ⟨x.take n, x.drop n, (List.take_append_drop n x).symm, ?_⟩
  rw [if_pos hl, if_pos (by simp [hl]), if_pos (by simp [hl])]
  conv_lhs => rw [← List.take_append_drop n x]
  exact wE_up H hs _ _

def conv_of {u s : ℝ} (hs : 0 ≤ s) (n : ℕ) (hn : 1 ≤ n) (h : Bd c s * Zn nm n u s < 1) :
    Z nm u s < ⊤ := by
  rw [Z_eq]
  exact geo _ (Bd c s) (Zn_add H hs) (fun n => Zn_ne_top n u s) n hn h

omit H in
def Zn_tendsto {u s : ℝ} (h : Z nm u s < ⊤) : Tendsto (fun n => Zn nm n u s) atTop (𝓝 0) := by
  rw [Z_eq] at h
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne

def cont_Zn (n : ℕ) : Continuous fun p : ℝ × ℝ => Zn nm n p.1 p.2 := by
  unfold Zn
  refine continuous_finsetSum _ fun x _ => ?_
  unfold wE
  by_cases hx : Red x
  · simp only [if_pos hx]
    refine ENNReal.continuous_ofReal.comp ?_
    unfold w
    refine Continuous.mul (by fun_prop) ?_
    exact Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl (nmpos H x).ne')
  · simp only [if_neg hx]; exact continuous_const

def cont_Bd : Continuous fun s : ℝ => Bd c s := by
  unfold Bd
  refine ENNReal.continuous_ofReal.comp ?_
  exact Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl H.cpos.ne')

def Z_open {u s : ℝ} (hs : 0 < s) (h : Z nm u s < ⊤) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (u, s), Z nm p.1 p.2 < ⊤ := by
  have h0 : Tendsto (fun n => Bd c s * Zn nm n u s) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := Bd c s) (Zn_tendsto h) (Or.inr ENNReal.ofReal_ne_top)
    simpa using this
  obtain ⟨n, hn1, hn⟩ := ((h0.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  have ht : Tendsto (fun p : ℝ × ℝ => Bd c p.2 * Zn nm n p.1 p.2) (𝓝 (u, s))
      (𝓝 (Bd c s * Zn nm n u s)) := by
    refine ENNReal.Tendsto.mul ?_ (Or.inr (Zn_ne_top n u s)) ?_ (Or.inr ENNReal.ofReal_ne_top)
    · exact ((cont_Bd H).comp continuous_snd).tendsto (u, s)
    · exact (cont_Zn H n).tendsto (u, s)
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, s), 0 < p.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hs)
  filter_upwards [ht.eventually (gt_mem_nhds hn1), hpos] with p hp hp2
  exact conv_of H hp2.le n hn hp

end


def FP (σ : ℤ) (L : ℕ) (x : Wd) : Prop :=
  σ * chi x = L ∧ ∀ k < x.length, σ * chi (x.take k) ≠ L

noncomputable instance (σ : ℤ) (L : ℕ) (x : Wd) : Decidable (FP σ L x) := Classical.propDecidable _

def ch_abs {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (l : Lt) : σ * ch l ≤ 1 := by
  unfold ch; rcases hσ with rfl | rfl <;> split_ifs <;> norm_num

def ivt {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (L : ℕ) (x : Wd) (h : (L : ℤ) ≤ σ * chi x) :
    ∃ k ≤ x.length, σ * chi (x.take k) = L := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨0, le_rfl, by simp [chi_nil] at h ⊢; omega⟩
  | append_singleton x l ih =>
    by_cases h' : (L : ℤ) ≤ σ * chi x
    · obtain ⟨k, hk, e⟩ := ih h'
      exact ⟨k, by simp; omega, by rw [List.take_append_of_le_length hk]; exact e⟩
    · refine ⟨x.length + 1, by simp, ?_⟩
      rw [List.take_of_length_le (by simp)]
      rw [chi_append] at h ⊢
      have h1 : chi [l] = ch l := by simp [chi]
      rw [h1] at h ⊢
      have := ch_abs hσ l
      rw [mul_add] at h ⊢
      omega

def exFP {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (L : ℕ) (x : Wd) (h : (L : ℤ) ≤ σ * chi x) :
    ∃ y z, x = y ++ z ∧ FP σ L y := by
  classical
  have hex : ∃ k, k ≤ x.length ∧ σ * chi (x.take k) = L := ivt hσ L x h
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨x.take (Nat.find hex), x.drop (Nat.find hex), (List.take_append_drop _ x).symm, h2, ?_⟩
  intro k hk e
  rw [List.length_take] at hk
  rw [List.take_take, min_eq_left (by omega)] at e
  exact Nat.find_min hex (by omega) ⟨by omega, e⟩

noncomputable def fp (nm : Wd → ℝ) (s : ℝ) (σ : ℤ) (L : ℕ) : ℝ≥0∞ :=
  ∑' x, if FP σ L x then wE nm 0 s x else 0

noncomputable def Al (nm : Wd → ℝ) (s : ℝ) (σ : ℤ) (L : ℕ) : ℝ≥0∞ :=
  ∑' x, if σ * chi x = L then wE nm 0 s x else 0

noncomputable def A0 (nm : Wd → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∑' x, if chi x = 0 then wE nm 0 s x else 0

section
variable {nm : Wd → ℝ} {c : ℝ} (H : QM nm c)
include H

def fp_add {s : ℝ} (hs : 0 ≤ s) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n m : ℕ) :
    fp nm s σ (n + m) ≤ Bd c s * (fp nm s σ n * fp nm s σ m) := by
  refine split _ _ _ _ fun x hx => ?_
  have hl : FP σ (n + m) x := by by_contra h; simp [h] at hx
  obtain ⟨y, z, rfl, hy⟩ := exFP hσ n x (by rw [hl.1]; push_cast; omega)
  refine ⟨y, z, rfl, ?_⟩
  have hz : FP σ m z := by
    obtain ⟨a, b⟩ := hl
    refine ⟨?_, fun k hk e => ?_⟩
    · rw [chi_append, mul_add, hy.1] at a; push_cast at a; omega
    · apply b (y.length + k) (by simp; omega)
      rw [List.take_append, List.take_of_length_le (by omega), chi_append, mul_add, hy.1]
      simp only [Nat.add_sub_cancel_left]
      rw [e]; push_cast; rfl
  rw [if_pos hl, if_pos hy, if_pos hz]
  exact wE_up H hs _ _

def Al_le {s : ℝ} (hs : 0 ≤ s) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (n : ℕ) :
    Al nm s σ n ≤ Bd c s * (fp nm s σ n * A0 nm s) := by
  refine split _ _ _ _ fun x hx => ?_
  have hl : σ * chi x = n := by by_contra h; simp [h] at hx
  obtain ⟨y, z, rfl, hy⟩ := exFP hσ n x hl.ge
  refine ⟨y, z, rfl, ?_⟩
  have hz : chi z = 0 := by
    rw [chi_append, mul_add, hy.1] at hl
    rcases hσ with rfl | rfl <;> omega
  rw [if_pos hl, if_pos hy, if_pos hz]
  exact wE_up H hs _ _

omit H in
def wE_u (u s : ℝ) (x : Wd) :
    wE nm u s x = ENNReal.ofReal (Real.exp (-u * chi x)) * wE nm 0 s x := by
  unfold wE w
  split_ifs
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; simp
  · simp

omit H in
def Z_le (u s : ℝ) : Z nm u s ≤
    (∑' L : ℕ, ENNReal.ofReal (Real.exp (-u * L)) * Al nm s 1 L) +
    ∑' L : ℕ, ENNReal.ofReal (Real.exp (u * L)) * Al nm s (-1) L := by
  unfold Al
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm (β := Wd), ENNReal.tsum_comm (β := Wd), ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [wE_u]
  rcases le_total 0 (chi x) with h | h
  · refine le_trans ?_ le_self_add
    refine le_trans ?_ (ENNReal.le_tsum (chi x).toNat)
    have e : ((chi x).toNat : ℤ) = chi x := Int.toNat_of_nonneg h
    rw [if_pos (by rw [e]; ring)]
    have e' : (((chi x).toNat : ℕ) : ℝ) = (chi x : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) e
    rw [e']
  · refine le_trans ?_ le_add_self
    refine le_trans ?_ (ENNReal.le_tsum (-chi x).toNat)
    have e : ((-chi x).toNat : ℤ) = -chi x := Int.toNat_of_nonneg (by omega)
    rw [if_pos (by rw [e]; ring)]
    have e' : (((-chi x).toNat : ℕ) : ℝ) = -(chi x : ℝ) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) e
    rw [e', mul_neg, neg_mul]

omit H in
def fp_zero_ne_top (s : ℝ) (σ : ℤ) : fp nm s σ 0 ≠ ⊤ := by
  unfold fp
  rw [tsum_eq_single []]
  · split_ifs
    · exact wE_ne_top _ _ _
    · simp
  · intro x hx
    rw [if_neg]
    intro h
    exact h.2 0 (List.length_pos_of_ne_nil hx) (by simp [chi_nil])

def fp_ne_zero (s : ℝ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (L : ℕ) : fp nm s σ L ≠ 0 := by
  have key : ∃ β : Bool, ∀ n, σ * chi (List.replicate n ((0, β) : Lt)) = n := by
    rcases hσ with rfl | rfl
    · exact ⟨true, fun n => by simp [chi, ch]⟩
    · exact ⟨false, fun n => by simp [chi, ch]⟩
  obtain ⟨β, hβ⟩ := key
  intro h
  have := ENNReal.tsum_eq_zero.1 h (List.replicate L ((0, β) : Lt))
  have hfp : FP σ L (List.replicate L ((0, β) : Lt)) := by
    refine ⟨hβ L, fun k hk => ?_⟩
    rw [List.length_replicate] at hk
    rw [List.take_replicate, min_eq_left hk.le, hβ]
    exact_mod_cast hk.ne
  rw [if_pos hfp] at this
  have hr : Red (List.replicate L ((0, β) : Lt)) := by
    exact List.isChain_replicate_of_rel _ (fun _ => rfl)
  unfold wE at this
  rw [if_pos hr] at this
  exact absurd this (ENNReal.ofReal_pos.2 (wpos H _ _ _)).ne'

omit H in
def fp_last {σ : ℤ} {L : ℕ} (hL : 1 ≤ L) {x : Wd} (h : FP σ L x) :
    ∃ y l, x = y ++ [l] ∧ l.1 = 0 := by
  rcases List.eq_nil_or_concat x with rfl | ⟨y, l, rfl⟩
  · have := h.1; simp [chi_nil] at this; omega
  · refine ⟨y, l, by simp, ?_⟩
    by_contra hl
    have h1 := h.1
    have h2 := h.2 y.length (by simp)
    simp only [List.concat_eq_append, List.take_left'] at h1 h2
    rw [chi_append] at h1
    apply h2
    have : chi [l] = 0 := by simp [chi, ch, hl]
    rw [this] at h1
    simpa using h1

omit H in
def fp_prefix {σ : ℤ} {L : ℕ} {x y : Wd} (hx : FP σ L x) (hy : FP σ L y) (h : x <+: y) :
    x = y := by
  obtain ⟨z, rfl⟩ := h
  by_contra hne
  apply hy.2 x.length
  · rcases z with _ | ⟨a, z⟩
    · simp at hne
    · simp
  · rw [List.take_left' rfl]; exact hx.1

noncomputable def kp (nm : Wd → ℝ) (s : ℝ) : ℝ≥0∞ := min (wE nm 0 s [(1, true)]) (wE nm 0 s [(1, false)])

noncomputable def con (y : Wd) : Lt := if y.head? = some (1, false) then (1, false) else (1, true)

noncomputable def tail (nm : Wd → ℝ) (s : ℝ) (L : ℕ) : ℝ≥0∞ :=
  ∑' x, if chi x = 0 ∧ L ≤ x.length then wE nm 0 s x else 0

def join {s : ℝ} (hs : 0 ≤ s) {L : ℕ} (hL : 1 ≤ L) :
    kp nm s * (fp nm s 1 L * fp nm s (-1) L) ≤ tail nm s L := by
  classical
  have e : kp nm s * (fp nm s 1 L * fp nm s (-1) L) = ∑' p : Wd × Wd, kp nm s *
      ((if FP 1 L p.1 then wE nm 0 s p.1 else 0) * (if FP (-1) L p.2 then wE nm 0 s p.2 else 0)) := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod (f := fun a b => (if FP 1 L a then wE nm 0 s a else 0) * (if FP (-1) L b then wE nm 0 s b else 0))]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rfl
  rw [e]
  set F : Wd × Wd → ℝ≥0∞ := fun p => kp nm s *
      ((if FP 1 L p.1 then wE nm 0 s p.1 else 0) * (if FP (-1) L p.2 then wE nm 0 s p.2 else 0)) with hF
  let S : Set (Wd × Wd) := {p | FP 1 L p.1 ∧ FP (-1) L p.2}
  have hsupp : Function.support F ⊆ S := by
    intro p hp
    by_contra hn
    apply hp
    rw [hF]
    by_cases h1 : FP 1 L p.1
    · have h2 : ¬ FP (-1) L p.2 := fun h2 => hn ⟨h1, h2⟩
      simp [h2]
    · simp [h1]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let j : S → Wd := fun p => p.1.1 ++ con p.1.2 :: p.1.2
  have hj : Function.Injective j := by
    rintro ⟨⟨x, y⟩, hx, hy⟩ ⟨⟨x', y'⟩, hx', hy'⟩ h
    simp only [j] at h hx hy hx' hy'
    have hxx : x = x' := by
      rcases List.prefix_or_prefix_of_prefix (l₁ := x) (l₂ := x') (l₃ := x ++ con y :: y)
        (List.prefix_append _ _) (by rw [h]; exact List.prefix_append _ _) with hh | hh
      · exact fp_prefix hx hx' hh
      · exact (fp_prefix hx' hx hh).symm
    subst hxx
    have := List.append_cancel_left h
    have := (List.cons.inj this).2
    subst this
    rfl
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective hj _)
  obtain ⟨⟨x, y⟩, hx, hy⟩ := p
  simp only [hF, j] at hx hy ⊢
  rw [if_pos hx, if_pos hy]
  have hcon : ch (con y) = 0 := by unfold con ch; split_ifs <;> simp_all
  have hchi : chi (x ++ con y :: y) = 0 := by
    rw [chi_append, chi_cons, hcon]
    have := hx.1; have := hy.1; omega
  have hlen : L ≤ (x ++ con y :: y).length := by
    have hb : ∀ z : Wd, (1:ℤ) * chi z ≤ z.length := by
      intro z
      induction z with
      | nil => simp [chi_nil]
      | cons a z ih =>
        have := ch_abs (Or.inl rfl : (1:ℤ) = 1 ∨ (1:ℤ) = -1) a
        rw [chi_cons]; simp only [List.length_cons]; push_cast; omega
    have := hb x
    rw [hx.1] at this
    simp only [List.length_append]; omega
  rw [if_pos ⟨hchi, hlen⟩]
  by_cases rx : Red x
  swap
  · simp [wE, rx]
  by_cases ry : Red y
  swap
  · simp [wE, ry]
  obtain ⟨x0, l, rfl, hl⟩ := fp_last hL hx
  have hcon1 : (con y).1 = 1 := by unfold con; split_ifs <;> rfl
  have r1 : Red (con y :: y) := by
    rcases y with _ | ⟨a, y⟩
    · exact FreeGroup.IsReduced.singleton
    · rw [Red, FreeGroup.isReduced_cons_cons]
      refine ⟨?_, ry⟩
      obtain ⟨a1, a2⟩ := a
      unfold con
      intro h
      split_ifs at h ⊢ with h2
      · simp at h2; exact h2.2.symm
      · simp at h2 h; cases a2 <;> simp_all
  have r2 : Red (x0 ++ [l] ++ con y :: y) := by
    have : Red ([l] ++ con y :: y) := by
      change Red (l :: con y :: y)
      rw [Red, FreeGroup.isReduced_cons_cons]
      refine ⟨fun h => ?_, r1⟩
      rw [hl, hcon1] at h; exact absurd h (by decide)
    exact rx.append_overlap this (by simp)
  have hk : kp nm s ≤ wE nm 0 s [con y] := by
    unfold kp con; split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  calc kp nm s * (wE nm 0 s (x0 ++ [l]) * wE nm 0 s y)
      ≤ wE nm 0 s [con y] * (wE nm 0 s (x0 ++ [l]) * wE nm 0 s y) := by gcongr
    _ = wE nm 0 s (x0 ++ [l]) * (wE nm 0 s [con y] * wE nm 0 s y) := by ring
    _ ≤ wE nm 0 s (x0 ++ [l]) * wE nm 0 s (con y :: y) := by
        gcongr
        exact wE_dn H hs (x := [con y]) r1
    _ ≤ _ := wE_dn H hs r2

omit H in
def tail_tendsto {s : ℝ} (h : A0 nm s < ⊤) : Tendsto (tail nm s) atTop (𝓝 0) := by
  set g : ℕ → ℝ≥0∞ := fun n => ∑' x : Wd, if chi x = 0 ∧ x.length = n then wE nm 0 s x else 0 with hg
  have h1 : ∑' n, g n = A0 nm s := by
    rw [hg, ENNReal.tsum_comm]
    refine tsum_congr fun x => ?_
    rw [tsum_eq_single x.length]
    · simp
    · intro n hn; rw [if_neg (fun h => hn h.2.symm)]
  have h2 := ENNReal.tendsto_sum_nat_add g (by rw [h1]; exact h.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) ?_
  intro L
  simp only [tail, hg]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun x => ?_
  split_ifs with hx
  · refine le_trans ?_ (ENNReal.le_tsum (x.length - L))
    rw [if_pos ⟨hx.1, by omega⟩]
  · exact zero_le

def A0_conv {s : ℝ} (hs : 0 ≤ s) (h : A0 nm s < ⊤) : ∃ u, Z nm u s < ⊤ := by
  have hk : kp nm s ≠ 0 := by
    have h1 : ∀ l : Lt, wE nm 0 s [l] ≠ 0 := by
      intro l
      unfold wE
      rw [if_pos FreeGroup.IsReduced.singleton]
      exact (ENNReal.ofReal_pos.2 (wpos H _ _ _)).ne'
    unfold kp
    exact (lt_min (pos_iff_ne_zero.2 (h1 _)) (pos_iff_ne_zero.2 (h1 _))).ne'
  have hkt : kp nm s ≠ ⊤ := ((min_le_left _ _).trans_lt (wE_ne_top _ _ _).lt_top).ne
  have hB0 : Bd c s ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos H.cpos _)).ne'
  have hBt : Bd c s ≠ ⊤ := ENNReal.ofReal_ne_top
  have hf : ∀ L, fp nm s 1 L ≠ ⊤ ∧ fp nm s (-1) L ≠ ⊤ := by
    intro L
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · exact ⟨fp_zero_ne_top _ _, fp_zero_ne_top _ _⟩
    have h1 := join H hs hL
    have h2 : tail nm s L < ⊤ := by
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun x => ?_) h
      split_ifs with a b b
      · exact le_rfl
      · exact absurd a.1 b
      · exact zero_le
      · exact zero_le
    have h3 : fp nm s 1 L * fp nm s (-1) L ≠ ⊤ := by
      intro e
      rw [e, ENNReal.mul_top hk] at h1
      exact absurd (top_le_iff.1 h1) h2.ne
    constructor
    · intro e; rw [e, ENNReal.top_mul (fp_ne_zero H s (Or.inr rfl) L)] at h3; exact h3 rfl
    · intro e; rw [e, ENNReal.mul_top (fp_ne_zero H s (Or.inl rfl) L)] at h3; exact h3 rfl
  obtain ⟨L, hL1, hL⟩ : ∃ L, 1 ≤ L ∧ Bd c s * Bd c s * (fp nm s 1 L * fp nm s (-1) L) < 1 := by
    have hlim : Tendsto (fun L => Bd c s * Bd c s * ((kp nm s)⁻¹ * tail nm s L)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := Bd c s * Bd c s * (kp nm s)⁻¹) (tail_tendsto h)
        (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hBt hBt) (ENNReal.inv_ne_top.2 hk)))
      simpa [mul_assoc] using this
    obtain ⟨L, a, b⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
    refine ⟨L, b, lt_of_le_of_lt ?_ a⟩
    refine mul_le_mul' le_rfl ?_
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hk) (Or.inl hkt), mul_comm]
    exact join H hs b
  set p := (Bd c s * fp nm s 1 L).toReal with hp
  set q := (Bd c s * fp nm s (-1) L).toReal with hq
  have hpt : Bd c s * fp nm s 1 L ≠ ⊤ := ENNReal.mul_ne_top hBt (hf L).1
  have hqt : Bd c s * fp nm s (-1) L ≠ ⊤ := ENNReal.mul_ne_top hBt (hf L).2
  have hp0 : 0 < p := ENNReal.toReal_pos (mul_ne_zero hB0 (fp_ne_zero H s (Or.inl rfl) L)) hpt
  have hq0 : 0 < q := ENNReal.toReal_pos (mul_ne_zero hB0 (fp_ne_zero H s (Or.inr rfl) L)) hqt
  have hpq : p * q < 1 := by
    rw [hp, hq, ← ENNReal.toReal_mul]
    rw [← ENNReal.toReal_one]
    apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top hpt hqt) ENNReal.one_ne_top).2
    calc _ = _ := by ring
      _ < _ := hL
  obtain ⟨y, hy1, hy2⟩ : ∃ y, q < y ∧ y < 1 / p := exists_between (by rw [lt_div_iff₀ hp0]; linarith)
  have hy0 : 0 < y := hq0.trans hy1
  have hLr : (L : ℝ) ≠ 0 := by positivity
  set u := -Real.log y / L with hu
  have eu1 : Real.exp (-u * L) = y := by
    rw [hu]; rw [show -(-Real.log y / L) * L = Real.log y by field_simp, Real.exp_log hy0]
  have eu2 : Real.exp (u * L) = y⁻¹ := by
    rw [← eu1, ← Real.exp_neg]; ring_nf
  have part : ∀ (σ : ℤ) (v : ℝ), (σ = 1 ∨ σ = -1) → (∀ n, fp nm s σ n ≠ ⊤) →
      Bd c s * (ENNReal.ofReal (Real.exp (v * L)) * fp nm s σ L) < 1 →
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (v * n)) * Al nm s σ n < ⊤ := by
    intro σ v hσ hft hlt
    have hg := geo (fun n : ℕ => ENNReal.ofReal (Real.exp (v * n)) * fp nm s σ n) (Bd c s) (by
      intro n m
      have e : ENNReal.ofReal (Real.exp (v * (n + m : ℕ))) =
          ENNReal.ofReal (Real.exp (v * n)) * ENNReal.ofReal (Real.exp (v * m)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; push_cast; ring_nf
      rw [e]
      calc _ ≤ ENNReal.ofReal (Real.exp (v * n)) * ENNReal.ofReal (Real.exp (v * m)) *
            (Bd c s * (fp nm s σ n * fp nm s σ m)) := by gcongr; exact fp_add H hs hσ n m
        _ = _ := by ring) (fun n => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hft n)) L hL1 hlt
    calc _ ≤ ∑' n : ℕ, (Bd c s * A0 nm s) * (ENNReal.ofReal (Real.exp (v * n)) * fp nm s σ n) := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          calc _ ≤ ENNReal.ofReal (Real.exp (v * n)) * (Bd c s * (fp nm s σ n * A0 nm s)) := by
                gcongr; exact Al_le H hs hσ n
            _ = _ := by ring
      _ = (Bd c s * A0 nm s) * ∑' n : ℕ, (ENNReal.ofReal (Real.exp (v * n)) * fp nm s σ n) :=
          ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hBt.lt_top h) hg
  refine ⟨u, lt_of_le_of_lt (Z_le u s) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)⟩
  · refine part 1 (-u) (Or.inl rfl) (fun n => (hf n).1) ?_
    rw [eu1]
    calc _ = ENNReal.ofReal y * (Bd c s * fp nm s 1 L) := by ring
      _ = ENNReal.ofReal (y * p) := by
        rw [ENNReal.ofReal_mul hy0.le, hp, ENNReal.ofReal_toReal hpt]
      _ < 1 := by
        rw [ENNReal.ofReal_lt_one]; rwa [lt_div_iff₀ hp0] at hy2
  · refine part (-1) u (Or.inr rfl) (fun n => (hf n).2) ?_
    rw [eu2]
    calc _ = ENNReal.ofReal y⁻¹ * (Bd c s * fp nm s (-1) L) := by ring
      _ = ENNReal.ofReal (y⁻¹ * q) := by
        rw [ENNReal.ofReal_mul (inv_pos.2 hy0).le, hq, ENNReal.ofReal_toReal hqt]
      _ < 1 := by
        rw [ENNReal.ofReal_lt_one, inv_mul_lt_iff₀ hy0]; linarith

end

noncomputable def mn (nm : Wd → ℝ) (u s : ℝ) : ℝ≥0∞ :=
  min (min (wE nm u s [(0, true)]) (wE nm u s [(0, false)]))
    (min (wE nm u s [(1, true)]) (wE nm u s [(1, false)]))

def mn_le (nm : Wd → ℝ) (u s : ℝ) (l : Lt) : mn nm u s ≤ wE nm u s [l] := by
  obtain ⟨a, b⟩ := l
  unfold mn
  fin_cases a <;> cases b <;> simp

def joinG (F1 F2 G : Wd → ℝ≥0∞) (κ : ℝ≥0∞) (P : Set (Wd × Wd)) (j : Wd × Wd → Wd)
    (hj : Set.InjOn j P) (h0 : ∀ p, p ∉ P → F1 p.1 * F2 p.2 = 0)
    (h : ∀ p ∈ P, κ * (F1 p.1 * F2 p.2) ≤ G (j p)) :
    κ * ((∑' x, F1 x) * ∑' x, F2 x) ≤ ∑' x, G x := by
  have e : κ * ((∑' x, F1 x) * ∑' x, F2 x) = ∑' p : Wd × Wd, κ * (F1 p.1 * F2 p.2) := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod (f := fun a b => F1 a * F2 b)]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [e]
  have hsupp : Function.support (fun p : Wd × Wd => κ * (F1 p.1 * F2 p.2)) ⊆ P := by
    intro p hp
    by_contra hn
    apply hp
    simp [h0 p hn]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine le_trans (ENNReal.tsum_le_tsum fun p : P => h p.1 p.2)
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun p : P => j p.1) ?_ G)
  intro p q hpq
  exact Subtype.ext (hj p.2 q.2 hpq)

def fin_con : ∀ l a : Lt, ∃ k : Lt, (l.1 = k.1 → l.2 = k.2) ∧ (k.1 = a.1 → k.2 = a.2) := by decide
def fin_alt : ∀ m l a : Lt, (m.1 = l.1 → m.2 = l.2) → (l.1 = a.1 → l.2 = a.2) →
    ∃ k : Lt, k ≠ l ∧ (m.1 = k.1 → m.2 = k.2) ∧ (k.1 = a.1 → k.2 = a.2) := by decide

def red_ins {x y : Wd} {k : Lt} : Red (x ++ k :: y) ↔ Red x ∧ Red y ∧
    (∀ l ∈ x.getLast?, l.1 = k.1 → l.2 = k.2) ∧ (∀ a ∈ y.head?, k.1 = a.1 → k.2 = a.2) := by
  simp only [Red, FreeGroup.IsReduced, List.isChain_append, List.isChain_cons, List.head?_cons,
    Option.mem_def, Option.some.injEq, forall_eq']
  tauto

def ex_con {x y : Wd} (hx : Red x) (hy : Red y) : ∃ k, Red (x ++ k :: y) := by
  obtain ⟨k, h1, h2⟩ := fin_con (x.getLast?.getD (0, true)) (y.head?.getD (0, true))
  refine ⟨k, red_ins.2 ⟨hx, hy, ?_, ?_⟩⟩
  · intro l hl; rw [Option.mem_def.1 hl] at h1; exact h1
  · intro l hl; rw [Option.mem_def.1 hl] at h2; exact h2

def ex_alt {x y : Wd} {l : Lt} (h : Red (x ++ l :: y)) : ∃ k, k ≠ l ∧ Red (x ++ k :: y) := by
  obtain ⟨hx, hy, h1, h2⟩ := red_ins.1 h
  obtain ⟨k, hk, a, b⟩ := fin_alt (x.getLast?.getD l) l (y.head?.getD l) (by
    cases e : x.getLast? with
    | none => simp
    | some m => simpa using h1 m e) (by
    cases e : y.head? with
    | none => simp
    | some m => simpa using h2 m e)
  refine ⟨k, hk, red_ins.2 ⟨hx, hy, ?_, ?_⟩⟩
  · intro l hl; rw [Option.mem_def.1 hl] at a; exact a
  · intro l hl; rw [Option.mem_def.1 hl] at b; exact b

section
variable {nm : Wd → ℝ} {c : ℝ} (H : QM nm c)
include H

def wE_letter_ne (u s : ℝ) (l : Lt) : wE nm u s [l] ≠ 0 := by
  unfold wE
  rw [if_pos FreeGroup.IsReduced.singleton]
  exact (ENNReal.ofReal_pos.2 (wpos H _ _ _)).ne'

def mn_ne_zero (u s : ℝ) : mn nm u s ≠ 0 := by
  unfold mn
  have := fun l => pos_iff_ne_zero.2 (wE_letter_ne H u s l)
  exact (lt_min (lt_min (this _) (this _)) (lt_min (this _) (this _))).ne'

omit H in
def mn_ne_top (u s : ℝ) : mn nm u s ≠ ⊤ :=
  ((mn_le nm u s (0, true)).trans_lt (wE_ne_top _ _ _).lt_top).ne

def Zn_super {u s : ℝ} (hs : 0 ≤ s) (n m : ℕ) :
    mn nm u s * (Zn nm n u s * Zn nm m u s) ≤ Zn nm (n + (1 + m)) u s := by
  classical
  rw [Zn_eq, Zn_eq, Zn_eq]
  let k : Wd × Wd → Lt := fun p => if h : Red p.1 ∧ Red p.2 then (ex_con h.1 h.2).choose else (0, true)
  refine joinG _ _ _ _ {p | p.1.length = n ∧ p.2.length = m} (fun p => p.1 ++ k p :: p.2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ h
    simp only at h hx hx'
    obtain ⟨h1, h2⟩ := List.append_inj h (by omega)
    rw [h1, (List.cons.inj h2).2]
  · rintro ⟨x, y⟩ h
    simp only [Set.mem_ofPred_eq, not_and_or] at h
    rcases h with h | h <;> simp [h]
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only at hx hy ⊢
    rw [if_pos hx, if_pos hy, if_pos (by simp; omega)]
    by_cases rx : Red x
    swap
    · simp [wE, rx]
    by_cases ry : Red y
    swap
    · simp [wE, ry]
    have hk : Red (x ++ k (x, y) :: y) := by
      simp only [k]; rw [dif_pos ⟨rx, ry⟩]; exact (ex_con rx ry).choose_spec
    calc mn nm u s * (wE nm u s x * wE nm u s y)
        ≤ wE nm u s [k (x, y)] * (wE nm u s x * wE nm u s y) := by gcongr; exact mn_le _ _ _ _
      _ = wE nm u s x * (wE nm u s [k (x, y)] * wE nm u s y) := by ring
      _ ≤ wE nm u s x * wE nm u s (k (x, y) :: y) := by
          gcongr
          exact wE_dn H hs (x := [k (x, y)]) (red_right hk)
      _ ≤ _ := wE_dn H hs hk

def Zn_bdd {u s : ℝ} (hs : 0 ≤ s) (h : Z nm u s < ⊤) (n : ℕ) : mn nm u s * Zn nm n u s ≤ 1 := by
  by_contra hcon
  rw [not_le] at hcon
  have hge : ∀ j : ℕ, Zn nm n u s ≤ Zn nm (n + j * (n + 1)) u s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : n + (j + 1) * (n + 1) = n + (1 + (n + j * (n + 1))) := by ring
      rw [e]
      refine le_trans ?_ (Zn_super H hs _ _)
      rw [← mul_assoc]
      calc Zn nm n u s ≤ 1 * Zn nm (n + j * (n + 1)) u s := by rw [one_mul]; exact ih
        _ ≤ _ := by gcongr
  have hlim := (Zn_tendsto h).comp (tendsto_atTop_mono (f := fun j : ℕ => j)
    (g := fun j => n + j * (n + 1)) (fun j => by nlinarith) tendsto_id)
  have h0 : Zn nm n u s ≤ 0 := ge_of_tendsto' hlim hge
  rw [le_zero_iff.1 h0] at hcon
  simp at hcon

def cont_wE (l : Wd) : Continuous fun p : ℝ × ℝ => wE nm p.1 p.2 l := by
  unfold wE
  by_cases hx : Red l
  · simp only [if_pos hx]
    refine ENNReal.continuous_ofReal.comp ?_
    unfold w
    refine Continuous.mul (by fun_prop) ?_
    exact Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl (nmpos H l).ne')
  · simp only [if_neg hx]; exact continuous_const

def cl_bdd {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ closure {t | Z nm (s * t) s < ⊤}) (n : ℕ) :
    mn nm (s * t) s * Zn nm n (s * t) s ≤ 1 := by
  have hc : IsClosed {t | mn nm (s * t) s * Zn nm n (s * t) s ≤ 1} := by
    refine isClosed_le ?_ continuous_const
    have hp : Continuous fun t : ℝ => ((s * t, s) : ℝ × ℝ) := by fun_prop
    have h1 : Continuous fun t : ℝ => mn nm (s * t) s := by
      unfold mn
      exact (((cont_wE H _).comp hp).min ((cont_wE H _).comp hp)).min
        (((cont_wE H _).comp hp).min ((cont_wE H _).comp hp))
    have h2 : Continuous fun t : ℝ => Zn nm n (s * t) s := (cont_Zn H n).comp hp
    rw [continuous_iff_continuousAt]
    intro t
    exact ENNReal.Tendsto.mul h1.continuousAt (Or.inr (Zn_ne_top n _ s)) h2.continuousAt
      (Or.inr (mn_ne_top _ _))
  exact closure_minimal (fun t ht => Zn_bdd H hs ht n) hc ht

def change {u s : ℝ} (hs : 0 ≤ s) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ x : Wd,
    x.length * wE nm u s x ≤ D * Zn nm x.length u s := by
  set M := ∑ l : Lt, wE nm u s [l] with hM
  have hMt : M ≠ ⊤ := (ENNReal.sum_lt_top.2 fun l _ => (wE_ne_top _ _ _).lt_top).ne
  have hm0 := mn_ne_zero H u s
  have hmt := mn_ne_top (nm := nm) u s
  have hB : Bd c s ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨(mn nm u s)⁻¹ * (Bd c s * Bd c s * M), ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm0)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hB) hMt), fun x => ?_⟩
  by_cases hx : Red x
  swap
  · simp [wE, hx]
  have key : ∀ i : Fin x.length, ∃ k, k ≠ x[i] ∧ Red (x.set i k) ∧
      wE nm u s x ≤ (mn nm u s)⁻¹ * (Bd c s * Bd c s * M) * wE nm u s (x.set i k) := by
    intro i
    have e : x = x.take i ++ x[i] :: x.drop (i + 1) := by
      change x = x.take i ++ x[(i:ℕ)] :: x.drop (i + 1)
      rw [← List.drop_eq_getElem_cons i.2, List.take_append_drop]
    obtain ⟨k, hk, hr⟩ := ex_alt (by rw [← e]; exact hx)
    have e2 : x.set i k = x.take i ++ k :: x.drop (i + 1) := by
      rw [List.set_eq_take_append_cons_drop, if_pos i.2]
    refine ⟨k, hk, by rw [e2]; exact hr, ?_⟩
    rw [e2]
    set p := x.take i
    set r := x.drop (i + 1)
    set l := x[i]
    have h1 : wE nm u s x ≤ Bd c s * (wE nm u s p * (Bd c s * (M * wE nm u s r))) := by
      conv_lhs => rw [e]
      refine (wE_up H hs _ _).trans ?_
      gcongr
      refine (wE_up H hs [l] r).trans ?_
      gcongr
      exact Finset.single_le_sum (f := fun l : Lt => wE nm u s [l]) (fun _ _ => zero_le) (Finset.mem_univ l)
    have h2 : mn nm u s * (wE nm u s p * wE nm u s r) ≤ wE nm u s (p ++ k :: r) := by
      calc mn nm u s * (wE nm u s p * wE nm u s r)
          ≤ wE nm u s [k] * (wE nm u s p * wE nm u s r) := by gcongr; exact mn_le _ _ _ _
        _ = wE nm u s p * (wE nm u s [k] * wE nm u s r) := by ring
        _ ≤ wE nm u s p * wE nm u s (k :: r) := by
            gcongr
            exact wE_dn H hs (x := [k]) (red_right hr)
        _ ≤ _ := wE_dn H hs hr
    calc wE nm u s x ≤ Bd c s * (wE nm u s p * (Bd c s * (M * wE nm u s r))) := h1
      _ = ((mn nm u s)⁻¹ * mn nm u s) * (Bd c s * (wE nm u s p * (Bd c s * (M * wE nm u s r)))) := by
          rw [ENNReal.inv_mul_cancel hm0 hmt, one_mul]
      _ = (mn nm u s)⁻¹ * (Bd c s * Bd c s * M) * (mn nm u s * (wE nm u s p * wE nm u s r)) := by ring
      _ ≤ _ := by gcongr
  choose k hk1 hk2 hk3 using key
  set D := (mn nm u s)⁻¹ * (Bd c s * Bd c s * M)
  have hinj : Function.Injective fun i : Fin x.length => x.set i (k i) := by
    intro i j hij
    by_contra hne
    have hne' : (j : ℕ) ≠ i := fun h => hne (Fin.ext h.symm)
    have h1 : (x.set i (k i))[(i:ℕ)]'(by simp) = (x.set j (k j))[(i:ℕ)]'(by simp) := by
      have : x.set i (k i) = x.set j (k j) := hij
      simp only [this]
    rw [List.getElem_set_self, List.getElem_set_ne hne'] at h1
    exact hk1 i h1
  calc (x.length : ℝ≥0∞) * wE nm u s x = ∑ i : Fin x.length, wE nm u s x := by simp
    _ ≤ ∑ i : Fin x.length, D * wE nm u s (x.set i (k i)) := Finset.sum_le_sum fun i _ => hk3 i
    _ = D * ∑ i : Fin x.length, wE nm u s (x.set i (k i)) := by rw [Finset.mul_sum]
    _ ≤ D * Zn nm x.length u s := by
        gcongr
        rw [← Finset.sum_image (f := fun y => wE nm u s y) (g := fun i : Fin x.length => x.set i (k i))
          (fun i _ j _ h => hinj h)]
        refine Finset.sum_le_sum_of_subset ?_
        intro y hy
        simp only [Finset.mem_image] at hy
        obtain ⟨i, -, rfl⟩ := hy
        exact mem_words.2 (by simp)

def wE_pow {t s s' : ℝ} (hs' : 0 < s') (hs : s' < s) (x : Wd) :
    wE nm (s * t) s x = wE nm (s' * t) s' x * wE nm (s' * t) s' x ^ ((s - s') / s') := by
  have hp := wpos H (s' * t) s' x
  unfold wE
  split_ifs
  · rw [ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_mul hp.le]
    congr 1
    have e : w nm (s' * t) s' x * w nm (s' * t) s' x ^ ((s - s') / s') = w nm (s' * t) s' x ^ (s / s') := by
      rw [← Real.rpow_one_add' hp.le (by
        have : 0 < (s - s') / s' := div_pos (by linarith) hs'
        linarith)]
      congr 1; field_simp; ring
    rw [e]
    unfold w
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg (nmpos H x).le _), ← Real.exp_mul,
      ← Real.rpow_mul (nmpos H x).le]
    congr 2 <;> field_simp
  · simp

def cl_conv {t s s' : ℝ} (hs' : 0 < s') (hs : s' < s)
    (ht : t ∈ closure {t | Z nm (s' * t) s' < ⊤}) : Z nm (s * t) s < ⊤ := by
  obtain ⟨D, hD, hch⟩ := change H (u := s' * t) (s := s') hs'.le
  set r := (s - s') / s' with hr
  have hr0 : 0 < r := div_pos (by linarith) hs'
  set C := (mn nm (s' * t) s')⁻¹ with hC
  have hCt : C ≠ ⊤ := ENNReal.inv_ne_top.2 (mn_ne_zero H _ _)
  have hZn : ∀ n, Zn nm n (s' * t) s' ≤ C := by
    intro n
    have := cl_bdd H hs'.le ht n
    rw [mul_comm] at this
    rw [hC, ENNReal.le_inv_iff_mul_le]; exact this
  have hx : ∀ n, 1 ≤ n → Zn nm n (s * t) s ≤ C * (D * C / n) ^ r := by
    intro n hn
    unfold Zn
    calc _ ≤ ∑ x ∈ words n, wE nm (s' * t) s' x * (D * C / n) ^ r := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [wE_pow H hs' hs]
          have hl := mem_words.1 hx
          gcongr
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp; omega)) (Or.inl (by simp)), mul_comm, ← hl]
          refine (hch x).trans ?_
          gcongr
          exact hZn _
      _ = Zn nm n (s' * t) s' * (D * C / n) ^ r := by rw [← Finset.sum_mul]; rfl
      _ ≤ _ := by gcongr; exact hZn n
  have hlim : Tendsto (fun n : ℕ => Bd c s * (C * (D * C / n) ^ r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => D * C / (n : ℝ≥0∞)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := D * C) ENNReal.tendsto_inv_nat_nhds_zero
        (Or.inr (ENNReal.mul_ne_top hD hCt))
      simpa [div_eq_mul_inv] using this
    have h2 := (ENNReal.continuous_rpow_const (y := r)).tendsto 0 |>.comp h1
    rw [ENNReal.zero_rpow_of_pos hr0] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := Bd c s * C) h2
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt))
    simpa [mul_assoc] using h3
  obtain ⟨n, a, b⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  refine conv_of H (by linarith) n b (lt_of_le_of_lt ?_ a)
  gcongr
  exact hx n b

omit H in
def A0_le_Z (u s : ℝ) : A0 nm s ≤ Z nm u s := by
  refine ENNReal.tsum_le_tsum fun x => ?_
  split_ifs with h
  · rw [wE_u u, h]; simp
  · exact zero_le

def A0_top {s : ℝ} (hs : s ≤ 0) : A0 nm s = ⊤ := by
  have hi : Function.Injective fun n : ℕ => List.replicate n ((1, true) : Lt) := by
    intro n m h; simpa using congrArg List.length h
  refine top_le_iff.1 (le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hi _))
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have h0 : chi (List.replicate n ((1, true) : Lt)) = 0 := by simp [chi, ch]
  have hr : Red (List.replicate n ((1, true) : Lt)) := List.isChain_replicate_of_rel _ (fun _ => rfl)
  simp only [h0, if_true, wE, if_pos hr, w]
  rw [ENNReal.one_le_ofReal]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  exact Real.one_le_rpow (H.one _ hr) (by linarith)

def T_bdd (β : Bool) {t s : ℝ} (hs : 0 < s) (h : Z nm (s * t) s < ⊤) :
    0 < t * ch (0, β) + Real.log (nm [(0, β)]) := by
  have hi : Function.Injective fun n : ℕ => List.replicate n ((0, β) : Lt) := by
    intro n m h; simpa using congrArg List.length h
  have h1 : ∑' n, wE nm (s * t) s (List.replicate n ((0, β) : Lt)) ≠ ⊤ :=
    (lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective hi _) h).ne
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h1
  obtain ⟨n, a, b⟩ := ((h2.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  have hr : Red (List.replicate n ((0, β) : Lt)) := List.isChain_replicate_of_rel _ (fun _ => rfl)
  rw [wE, if_pos hr, ENNReal.ofReal_lt_one] at a
  have hnm : ∀ n, Real.log (nm (List.replicate (n+1) ((0, β) : Lt))) ≤ (n+1) * Real.log (nm [(0, β)]) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : List.replicate (n+1+1) ((0, β) : Lt) = [(0, β)] ++ List.replicate (n+1) ((0, β) : Lt) := rfl
      rw [e]
      have := Real.log_le_log (nmpos H _) (H.sub [(0, β)] (List.replicate (n+1) ((0, β) : Lt)))
      rw [Real.log_mul (nmpos H _).ne' (nmpos H _).ne'] at this
      push_cast at ih ⊢
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hch : chi (List.replicate (m+1) ((0, β) : Lt)) = (m+1) * ch (0, β) := by simp [chi]
  have h3 := Real.log_neg (wpos H _ _ _) a
  rw [w, Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (nmpos H _) _).ne', Real.log_exp,
    Real.log_rpow (nmpos H _), hch] at h3
  push_cast at h3
  have h4 := hnm m
  have h5 : 0 < s * ((m+1) * (t * ch (0, β) + Real.log (nm [(0, β)]))) := by nlinarith
  have hm : (0:ℝ) < m + 1 := by positivity
  exact (mul_pos_iff_of_pos_left hm).1 ((mul_pos_iff_of_pos_left hs).1 h5)

def choose_t (hne : ∃ s u, 0 < s ∧ Z nm u s < ⊤) : ∃ t ss : ℝ,
    (∀ s, ss < s → Z nm (s * t) s < ⊤) ∧ (∀ s, s ≤ ss → A0 nm s = ⊤) ∧
    (∀ s u, 0 < s → Z nm u s < ⊤ → ss < s) := by
  set S : Set ℝ := {s | 0 < s ∧ ∃ u, Z nm u s < ⊤} with hS
  have hSne : S.Nonempty := by obtain ⟨s, u, a, b⟩ := hne; exact ⟨s, a, u, b⟩
  have hbd : BddBelow S := ⟨0, fun s hs => hs.1.le⟩
  set ss := sInf S with hss
  have h0 : 0 ≤ ss := le_csInf hSne fun s hs => hs.1.le
  have hopen : ∀ s u, 0 < s → Z nm u s < ⊤ → ss < s := by
    intro s u hs h
    have h1 := Z_open H hs h
    have hc : Tendsto (fun s' : ℝ => ((u, s') : ℝ × ℝ)) (𝓝 s) (𝓝 (u, s)) :=
      (by fun_prop : Continuous fun s' : ℝ => ((u, s') : ℝ × ℝ)).tendsto s
    have h2 := (hc.eventually h1).and (lt_mem_nhds hs)
    obtain ⟨s', ⟨a, b⟩, hlt⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Iio s ∈ 𝓝[<] s)).exists
    exact (csInf_le hbd ⟨b, u, a⟩).trans_lt hlt
  have hT : ∀ s, ss < s → ∃ t, Z nm (s * t) s < ⊤ := by
    intro s hs
    obtain ⟨s0, ⟨hs0, u, hu⟩, hlt⟩ := exists_lt_of_csInf_lt hSne hs
    refine ⟨u / s0, cl_conv H hs0 hlt (subset_closure ?_)⟩
    change Z nm (s0 * (u / s0)) s0 < ⊤
    rw [mul_div_cancel₀ _ hs0.ne']; exact hu
  have hmono : ∀ s s' t, ss < s → s < s' → Z nm (s * t) s < ⊤ → Z nm (s' * t) s' < ⊤ := by
    intro s s' t h1 h2 h3
    exact cl_conv H (by linarith) h2 (subset_closure h3)
  choose! τ hτ using hT
  let sq : ℕ → ℝ := fun n => ss + 1 / ((n : ℝ) + 1)
  have hsq : ∀ n, ss < sq n := fun n => by simp only [sq]; have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                                           linarith
  have hsql : Tendsto sq atTop (𝓝 ss) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [sq] using this.const_add ss
  have hmem : ∀ n, τ (sq n) ∈ Set.Icc (-Real.log (nm [(0, true)])) (Real.log (nm [(0, false)])) := by
    intro n
    have h1 := T_bdd H true (by linarith [hsq n]) (hτ _ (hsq n))
    have h2 := T_bdd H false (by linarith [hsq n]) (hτ _ (hsq n))
    simp [ch] at h1 h2
    constructor <;> linarith
  obtain ⟨t, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨t, ss, ?_, ?_, hopen⟩
  · intro s hs
    have hm1 : ss < (ss + s) / 2 := by linarith
    refine cl_conv H (s' := (ss + s) / 2) (by linarith) (by linarith) ?_
    refine mem_closure_of_tendsto hlim ?_
    have := (hsql.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hm1)
    filter_upwards [this] with n hn
    exact hmono _ _ _ (hsq _) hn (hτ _ (hsq _))
  · intro s hs
    rcases le_or_gt s 0 with h | h
    · exact A0_top H h
    · by_contra hcon
      obtain ⟨u, hu⟩ := A0_conv H h.le (lt_top_iff_ne_top.2 hcon)
      exact absurd (hopen s u h hu) (not_lt.2 hs)

end

open Matrix in
noncomputable def fr (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Real.sqrt (∑ i, ∑ j, M i j ^ 2)

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev V3 := Fin 3 → ℝ

noncomputable def Qm : M3 := !![1/3, -2/3, -2/3; -2/3, 1/3, -2/3; -2/3, -2/3, 1/3]

noncomputable def Pm (i : Fin 2) : M3 := if i = 0 then Qm else 1

def Qm_sq : Qm * Qm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qm, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

def Pm_sq (i : Fin 2) : Pm i * Pm i = 1 := by
  unfold Pm; split_ifs
  · exact Qm_sq
  · simp

noncomputable def dd (K : ℝ) (l : Lt) : V3 :=
  if l.1 = 0 then (if l.2 then ![K ^ 3, K⁻¹, K⁻¹ ^ 2] else ![K⁻¹ ^ 3, K, K ^ 2])
  else (if l.2 then ![K ^ 2, 3, K⁻¹ ^ 2 / 3] else ![K⁻¹ ^ 2, 1 / 3, 3 * K ^ 2])

noncomputable def Mt (K : ℝ) (l : Lt) : M3 := Pm l.1 * Matrix.diagonal (dd K l) * Pm l.1

noncomputable def tau (K : ℝ) (l : Lt) : ℝ :=
  if l.1 = 0 then (if l.2 then K ^ 3 else K ^ 2) else (if l.2 then K ^ 2 else 3 * K ^ 2)

noncomputable def sm (K : ℝ) (l : Lt) : V3 :=
  if l.1 = 0 then (if l.2 then ![0, K⁻¹ ^ 4, K⁻¹ ^ 5] else ![K⁻¹ ^ 5, K⁻¹, 0])
  else (if l.2 then ![0, 3 * K⁻¹ ^ 2, K⁻¹ ^ 4 / 3] else ![K⁻¹ ^ 4 / 3, K⁻¹ ^ 2 / 9, 0])

noncomputable def Em (K : ℝ) (l : Lt) : M3 := Pm l.1 * Matrix.diagonal (sm K l) * Pm l.1

def pdp (P : M3) (d : V3) (i j : Fin 3) :
    (P * Matrix.diagonal d * P) i j = P i 0 * d 0 * P 0 j + P i 1 * d 1 * P 1 j + P i 2 * d 2 * P 2 j := by
  rw [← Fin.sum_univ_three (fun k => P i k * d k * P k j)]
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

noncomputable def ev (l : Lt) : V3 :=
  if l.1 = 0 then (if l.2 then ![1/3, -2/3, -2/3] else ![-2/3, -2/3, 1/3])
  else (if l.2 then ![1, 0, 0] else ![0, 0, 1])

def e0 : V3 := ![1, 1, 1]

section
variable {K : ℝ} (hK : 10000 ≤ K)
include hK

def tau_pos (l : Lt) : 0 < tau K l := by
  have : 0 < K := by linarith
  unfold tau; split_ifs <;> positivity

def Mt_eq (l : Lt) : Mt K l = tau K l • (Matrix.vecMulVec (ev l) (ev l) + Em K l) := by
  have hK0 : K ≠ 0 := by intro h; subst h; norm_num at hK
  have h1 : dd K l = tau K l • ((if l.2 then ![1, 0, 0] else ![0, 0, 1]) + sm K l) := by
    obtain ⟨a, b⟩ := l
    fin_cases a <;> cases b <;> ext i <;> fin_cases i <;> simp [dd, tau, sm] <;> field_simp <;> norm_num
  have h2 : Matrix.vecMulVec (ev l) (ev l) =
      Pm l.1 * Matrix.diagonal (if l.2 then ![1, 0, 0] else ![0, 0, 1]) * Pm l.1 := by
    obtain ⟨a, b⟩ := l
    ext i j
    rw [pdp]
    fin_cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
      simp [ev, Pm, Qm, Matrix.vecMulVec_apply, Matrix.one_apply] <;> norm_num
  rw [h2, Mt, Em, h1, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  rw [Matrix.diagonal_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rfl

def sm_bd (l : Lt) (i : Fin 3) : 0 ≤ sm K l i ∧ sm K l i ≤ 1 / 2000 := by
  set k := K⁻¹ with hk
  have hk0 : 0 ≤ k := by positivity
  have hk1 : k ≤ 1 / 10000 := by
    rw [hk]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have p2 : k ^ 2 ≤ 1 / 10000 := by nlinarith
  have p4 : k ^ 4 ≤ 1 / 10000 := by
    calc k ^ 4 ≤ (1 / 10000) ^ 4 := by gcongr
      _ ≤ _ := by norm_num
  have p5 : k ^ 5 ≤ 1 / 10000 := by
    calc k ^ 5 ≤ (1 / 10000) ^ 5 := by gcongr
      _ ≤ _ := by norm_num
  have q2 : 0 ≤ k ^ 2 := by positivity
  have q4 : 0 ≤ k ^ 4 := by positivity
  have q5 : 0 ≤ k ^ 5 := by positivity
  obtain ⟨a, b⟩ := l
  fin_cases a <;> cases b <;> fin_cases i <;> simp [sm, ← hk] <;> (try constructor) <;>
    first | linarith | positivity | (norm_num; done)

def Em_bd (l : Lt) (i j : Fin 3) : |Em K l i j| ≤ 1 / 576 := by
  have h0 := sm_bd hK l 0
  have h1 := sm_bd hK l 1
  have h2 := sm_bd hK l 2
  have : Em K l i j = ∑ k, Pm l.1 i k * sm K l k * Pm l.1 k j := by
    simp [Em, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [this, Fin.sum_univ_three, abs_le]
  unfold Pm Qm
  split_ifs
  · fin_cases i <;> fin_cases j <;> simp <;> constructor <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> (try constructor) <;> linarith

def Em_vec (l : Lt) (v : V3) : ‖(Em K l).mulVec v‖ ≤ ‖v‖ / 192 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ j, Em K l i j * v j| ≤ ∑ j : Fin 3, 1 / 576 * ‖v‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        have := norm_le_pi_norm v j
        rw [Real.norm_eq_abs] at this
        exact mul_le_mul (Em_bd hK l i j) this (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

def Mt_vec (l : Lt) (v : V3) :
    (Mt K l).mulVec v = tau K l • ((ev l ⬝ᵥ v) • ev l + (Em K l).mulVec v) := by
  rw [Mt_eq hK, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
  simp

omit hK in
def ev_dot (l : Lt) (v : V3) : |ev l ⬝ᵥ v| ≤ 2 * ‖v‖ := by
  have h := fun i => norm_le_pi_norm v i
  simp only [Real.norm_eq_abs, abs_le] at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have := norm_nonneg v
  rw [dotProduct, Fin.sum_univ_three, abs_le]
  obtain ⟨a, b⟩ := l
  fin_cases a <;> cases b <;> simp [ev] <;> constructor <;> linarith

def Nice (e : V3) : Prop := ‖e‖ ≤ 1 ∧ 2 / 3 ≤ ‖e‖

omit hK in
def nice_of (e : V3) (h : ∀ i, |e i| ≤ 1) (i : Fin 3) (hi : 2 / 3 ≤ |e i|) : Nice e :=
  ⟨(pi_norm_le_iff_of_nonneg one_pos.le).2 h, hi.trans (norm_le_pi_norm e i)⟩

omit hK in
def nice_e0 : Nice e0 := nice_of _ (by intro i; fin_cases i <;> simp [e0]) 0 (by norm_num [e0])

omit hK in
def nice_ev (l : Lt) : Nice (ev l) := by
  obtain ⟨a, b⟩ := l
  fin_cases a <;> cases b
  · exact nice_of _ (by intro i; fin_cases i <;> norm_num [ev, abs_le]) 0 (by norm_num [ev, abs_div])
  · exact nice_of _ (by intro i; fin_cases i <;> norm_num [ev, abs_le]) 1 (by norm_num [ev, abs_div])
  · exact nice_of _ (by intro i; fin_cases i <;> norm_num [ev, abs_le]) 2 (by simp [ev]; norm_num)
  · exact nice_of _ (by intro i; fin_cases i <;> norm_num [ev, abs_le]) 0 (by norm_num [ev])

def okk (m : Lt) (e : V3) : Prop := 1 / 3 ≤ |ev m ⬝ᵥ e|

omit hK in
def ok_e0 (m : Lt) : okk m e0 := by
  obtain ⟨a, b⟩ := m
  unfold okk
  rw [dotProduct, Fin.sum_univ_three]
  fin_cases a <;> cases b <;> simp [ev, e0] <;> norm_num [abs_div]

omit hK in
def ok_ev (m l : Lt) (h : m.1 = l.1 → m.2 = l.2) : okk m (ev l) := by
  obtain ⟨a, b⟩ := m
  obtain ⟨a', b'⟩ := l
  unfold okk
  rw [dotProduct, Fin.sum_univ_three]
  fin_cases a <;> cases b <;> fin_cases a' <;> cases b' <;> simp at h <;> simp [ev, e0] <;> norm_num [abs_div]

def St (e v : V3) (lam : ℝ) : Prop := lam ≠ 0 ∧ ‖v - lam • e‖ ≤ |lam| / 24

omit hK in
def St_norm {e v : V3} {lam : ℝ} (hn : Nice e) (h : St e v lam) :
    |lam| ≤ 2 * ‖v‖ ∧ ‖v‖ ≤ 2 * |lam| := by
  obtain ⟨h0, h1⟩ := h
  have hl : 0 < |lam| := abs_pos.2 h0
  have e1 : ‖lam • e‖ = |lam| * ‖e‖ := norm_smul _ _
  have e2 : |lam| * ‖e‖ ≤ |lam| := by nlinarith [hn.1]
  have e3 : |lam| * (2/3) ≤ |lam| * ‖e‖ := by nlinarith [hn.2]
  have a1 : ‖v‖ ≤ ‖v - lam • e‖ + ‖lam • e‖ := by simpa using norm_add_le (v - lam • e) (lam • e)
  have a2 : ‖lam • e‖ ≤ ‖v‖ + ‖v - lam • e‖ := by
    have := norm_sub_le v (v - lam • e); simpa using this
  constructor <;> linarith

def step {m : Lt} {e v : V3} {lam : ℝ} (hok : okk m e) (hn : Nice e) (h : St e v lam) :
    ∃ lam', St (ev m) ((Mt K m).mulVec v) lam' ∧ tau K m / 4 * |lam| ≤ |lam'| ∧
      ∀ r : V3, ∀ ρ : ℝ, 0 ≤ ρ → ‖r‖ ≤ ρ * |lam| → ∃ (κ : ℝ) (r' : V3),
        (Mt K m).mulVec r = κ • (Mt K m).mulVec v + r' ∧ |κ| ≤ 8 * ρ ∧ ‖r'‖ ≤ ρ / 2 * |lam'| := by
  have hv := (St_norm hn h).2
  obtain ⟨h0, h1⟩ := h
  have hl : 0 < |lam| := abs_pos.2 h0
  have ht := tau_pos hK m
  set f := ev m ⬝ᵥ v with hf
  have hfl : |lam| / 4 ≤ |f| := by
    have e1 : f = lam * (ev m ⬝ᵥ e) + ev m ⬝ᵥ (v - lam • e) := by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    have e2 := ev_dot m (v - lam • e)
    have e3 : |lam| * (1 / 3) ≤ |lam * (ev m ⬝ᵥ e)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hok hl.le
    have e4 : |lam * (ev m ⬝ᵥ e)| ≤ |f| + |ev m ⬝ᵥ (v - lam • e)| := by
      have : lam * (ev m ⬝ᵥ e) = f - ev m ⬝ᵥ (v - lam • e) := by rw [e1]; ring
      rw [this]; exact abs_sub _ _
    linarith
  have hfpos : 0 < |f| := by linarith
  have hf0 : f ≠ 0 := abs_pos.1 hfpos
  have hEv := Em_vec hK m v
  have hlam' : |tau K m * f| = tau K m * |f| := by rw [abs_mul, abs_of_pos ht]
  refine ⟨tau K m * f, ⟨mul_ne_zero ht.ne' hf0, ?_⟩, ?_, ?_⟩
  · rw [Mt_vec hK, smul_add, smul_smul, add_sub_cancel_left, norm_smul, hlam', Real.norm_eq_abs,
      abs_of_pos ht]
    have : ‖(Em K m).mulVec v‖ ≤ |f| / 24 := by linarith
    calc _ ≤ tau K m * (|f| / 24) := by gcongr
      _ = _ := by ring
  · rw [hlam']
    calc _ = tau K m * (|lam| / 4) := by ring
      _ ≤ _ := by gcongr
  · intro r ρ hρ hr
    have hfr : |ev m ⬝ᵥ r| ≤ 2 * (ρ * |lam|) := (ev_dot m r).trans (by linarith)
    refine ⟨(ev m ⬝ᵥ r) / f, tau K m • ((Em K m).mulVec r - ((ev m ⬝ᵥ r) / f) • (Em K m).mulVec v), ?_, ?_, ?_⟩
    · rw [Mt_vec hK, Mt_vec hK, ← hf]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    · rw [abs_div, div_le_iff₀ hfpos]
      nlinarith
    · have hκ : |(ev m ⬝ᵥ r) / f| ≤ 8 * ρ := by
        rw [abs_div, div_le_iff₀ hfpos]; nlinarith
      have hEr := Em_vec hK m r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hlam']
      have : ‖(Em K m).mulVec r - ((ev m ⬝ᵥ r) / f) • (Em K m).mulVec v‖ ≤ ρ / 2 * |f| := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        have : |(ev m ⬝ᵥ r) / f| * ‖(Em K m).mulVec v‖ ≤ 8 * ρ * (2 * |lam| / 192) :=
          mul_le_mul hκ (by linarith) (norm_nonneg _) (by positivity)
        nlinarith
      calc _ ≤ tau K m * (ρ / 2 * |f|) := by gcongr
        _ = _ := by ring

noncomputable def wm (K : ℝ) (x : Wd) : M3 := (x.map (Mt K)).prod

noncomputable def hd (x : Wd) (e : V3) : V3 := match x with
  | [] => e
  | l :: _ => ev l

noncomputable def pt (K : ℝ) (x : Wd) : ℝ := (x.map fun l => tau K l / 4).prod

omit hK in
def nice_hd (x : Wd) {e : V3} (he : Nice e) : Nice (hd x e) := by
  cases x
  · exact he
  · exact nice_ev _

def word (x : Wd) {e v : V3} {lam : ℝ} (hx : Red x) (hok : ∀ l ∈ x.getLast?, okk l e)
    (hn : Nice e) (h : St e v lam) :
    ∃ lam', St (hd x e) ((wm K x).mulVec v) lam' ∧ pt K x * |lam| ≤ |lam'| ∧
      ∀ v' : V3, ∀ R : ℝ, 0 ≤ R → ‖v'‖ ≤ R * |lam| → ∃ (μ ρ : ℝ) (r : V3),
        (wm K x).mulVec v' = μ • (wm K x).mulVec v + r ∧ 0 ≤ ρ ∧ ‖r‖ ≤ ρ * |lam'| ∧
        |μ| + 16 * ρ ≤ 16 * R := by
  induction x with
  | nil =>
    refine ⟨lam, by simpa [wm, hd] using h, by simp [pt], fun v' R hR hv => ⟨0, R, v', by simp [wm], hR, hv, by simp⟩⟩
  | cons l x ih =>
    have hok' : ∀ l ∈ x.getLast?, okk l e := by
      intro l' hl'
      apply hok
      cases x with
      | nil => simp at hl'
      | cons a x => simpa [List.getLast?_cons_cons] using hl'
    obtain ⟨lam1, a1, a2, a3⟩ := ih (red_right (x := [l]) hx) hok'
    have hokl : okk l (hd x e) := by
      cases x with
      | nil => exact hok l (by simp)
      | cons a x =>
        rw [Red, FreeGroup.isReduced_cons_cons] at hx
        exact ok_ev l a hx.1
    obtain ⟨lam2, b1, b2, b3⟩ := step hK hokl (nice_hd x hn) a1
    have ew : ∀ v, (wm K (l :: x)).mulVec v = (Mt K l).mulVec ((wm K x).mulVec v) := by
      intro v; simp [wm, Matrix.mulVec_mulVec]
    refine ⟨lam2, by rw [ew]; exact b1, ?_, ?_⟩
    · have : pt K (l :: x) = tau K l / 4 * pt K x := by simp [pt]
      rw [this]
      have := (tau_pos hK l).le
      calc _ = tau K l / 4 * (pt K x * |lam|) := by ring
        _ ≤ tau K l / 4 * |lam1| := by gcongr
        _ ≤ _ := b2
    · intro v' R hR hv
      obtain ⟨μ, ρ, r, c1, c2, c3, c4⟩ := a3 v' R hR hv
      obtain ⟨κ, r', d1, d2, d3⟩ := b3 r ρ c2 c3
      refine ⟨μ + κ, ρ / 2, r', ?_, by positivity, d3, ?_⟩
      · rw [ew, ew, c1, Matrix.mulVec_add, Matrix.mulVec_smul, d1, add_smul, add_assoc]
      · have := abs_add_le μ κ; linarith

omit hK in
def fr_nonneg (M : M3) : 0 ≤ fr M := Real.sqrt_nonneg _

omit hK in
def fr_le (M : M3) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i j, |M i j| ≤ B) : fr M ≤ 3 * B := by
  unfold fr
  rw [Real.sqrt_le_left (by positivity)]
  calc ∑ i, ∑ j, M i j ^ 2 ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = _ := by simp; ring

omit hK in
def le_fr (M : M3) (i j : Fin 3) : |M i j| ≤ fr M := by
  unfold fr
  refine Real.abs_le_sqrt ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => M i j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)

omit hK in
def fr_mul (M N : M3) : fr (M * N) ≤ fr M * fr N := by
  let _ := Matrix.frobeniusNormedRing (α := ℝ) (m := Fin 3)
  have h : ∀ M : M3, fr M = ‖M‖ := by
    intro M
    rw [Matrix.frobenius_norm_def, fr, Real.sqrt_eq_rpow]
    simp
  rw [h, h, h]; exact norm_mul_le _ _

omit hK in
def vec_le (M : M3) : ‖M.mulVec e0‖ ≤ 3 * fr M := by
  rw [pi_norm_le_iff_of_nonneg (by have := fr_nonneg M; positivity)]
  intro i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.norm_eq_abs]
  simp only [e0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
  have := abs_add_three (M i 0) (M i 1) (M i 2)
  have := le_fr M i 0; have := le_fr M i 1; have := le_fr M i 2
  linarith

omit hK in
def st_e0 : St e0 e0 1 := ⟨one_ne_zero, by simp⟩

def fr_word (x : Wd) {e v : V3} {lam : ℝ} (hx : Red x) (hok : ∀ l ∈ x.getLast?, okk l e)
    (hn : Nice e) (h : St e v lam) : fr (wm K x) * |lam| ≤ 48 * ‖(wm K x).mulVec v‖ := by
  obtain ⟨lam', a1, a2, a3⟩ := word hK x hx hok hn h
  have hl : 0 < |lam| := abs_pos.2 h.1
  have hl' := (St_norm (nice_hd x hn) a1).1
  rw [← le_div_iff₀ hl]
  refine (fr_le _ (16 * ‖(wm K x).mulVec v‖ / |lam|) (by positivity) fun i j => ?_).trans (le_of_eq (by ring))
  obtain ⟨μ, ρ, r, c1, c2, c3, c4⟩ := a3 (Pi.single j 1) (1 / |lam|) (by positivity) (by
    rw [one_div, inv_mul_cancel₀ hl.ne', pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk])
  have e1 : wm K x i j = ((wm K x).mulVec (Pi.single j 1)) i := by simp
  rw [e1]
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm ((wm K x).mulVec (Pi.single j 1)) i).trans ?_
  rw [c1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  set N := ‖(wm K x).mulVec v‖
  have hN : 0 ≤ N := norm_nonneg _
  have h1 : ‖r‖ ≤ ρ * (2 * N) := c3.trans (by gcongr)
  calc _ ≤ (|μ| + 16 * ρ) * N := by nlinarith
    _ ≤ (16 * (1 / |lam|)) * N := by gcongr
    _ = _ := by ring

def wm_low (x : Wd) (hx : Red x) : pt K x ≤ 6 * fr (wm K x) := by
  obtain ⟨lam, a1, a2, -⟩ := word hK x hx (fun l _ => ok_e0 l) nice_e0 st_e0
  have := (St_norm (nice_hd x nice_e0) a1).1
  have := vec_le (wm K x)
  simp at a2
  linarith

omit hK in
def wm_append (x y : Wd) : wm K (x ++ y) = wm K x * wm K y := by simp [wm]

def wm_sup (x y : Wd) (h : Red (x ++ y)) :
    1 / 13824 * fr (wm K x) * fr (wm K y) ≤ fr (wm K (x ++ y)) := by
  obtain ⟨lam, a1, a2, -⟩ := word hK y (red_right h) (fun l _ => ok_e0 l) nice_e0 st_e0
  have h1 := fr_word hK y (red_right h) (fun l _ => ok_e0 l) nice_e0 st_e0
  have h2 := fr_word hK x (red_left h) (e := hd y e0) (by
    intro l hl
    cases y with
    | nil => exact ok_e0 l
    | cons a y =>
      have := (red_ins.1 h).2.2.1 l hl
      exact ok_ev l a this) (nice_hd y nice_e0) a1
  rw [Matrix.mulVec_mulVec, ← wm_append] at h2
  have h3 := vec_le (wm K (x ++ y))
  have h4 := (St_norm (nice_hd y nice_e0) a1).2
  simp at h1
  have := fr_nonneg (wm K x)
  have h5 : fr (wm K y) ≤ 96 * |lam| := by linarith
  nlinarith

def Mt_up (l : Lt) : fr (Mt K l) ≤ 6 * tau K l := by
  have ht := (tau_pos hK l).le
  refine (fr_le _ (2 * tau K l) (by positivity) fun i j => ?_).trans (le_of_eq (by ring))
  rw [Mt_eq hK]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  rw [abs_mul, abs_of_nonneg ht]
  have h1 := Em_bd hK l i j
  have h2 := fun i => (norm_le_pi_norm (ev l) i).trans (nice_ev l).1
  simp only [Real.norm_eq_abs] at h2
  have h3 : |ev l i * ev l j| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (h2 i) (abs_nonneg _) (h2 j)
  have h4 := abs_add_le (ev l i * ev l j) (Em K l i j)
  nlinarith

def wm_up (x : Wd) : fr (wm K x) ≤ 2 * (x.map fun l => 6 * tau K l).prod := by
  induction x with
  | nil =>
    simp only [wm, List.map_nil, List.prod_nil, mul_one]
    have : fr (1 : M3) = Real.sqrt 3 := by
      unfold fr; congr 1; simp [Matrix.one_apply]
    rw [this, Real.sqrt_le_left (by norm_num)]; norm_num
  | cons l x ih =>
    have e : wm K (l :: x) = Mt K l * wm K x := by simp [wm]
    rw [e, List.map_cons, List.prod_cons]
    have ht := (tau_pos hK l).le
    calc _ ≤ fr (Mt K l) * fr (wm K x) := fr_mul _ _
      _ ≤ (6 * tau K l) * (2 * (x.map fun l => 6 * tau K l).prod) :=
          mul_le_mul (Mt_up hK l) ih (fr_nonneg _) (by positivity)
      _ = _ := by ring

def Mt_mul_inv (a : Fin 2) (b : Bool) : Mt K (a, b) * Mt K (a, !b) = 1 := by
  have hK0 : K ≠ 0 := by intro h; subst h; norm_num at hK
  unfold Mt
  have e : Pm a * Matrix.diagonal (dd K (a, b)) * Pm a * (Pm a * Matrix.diagonal (dd K (a, !b)) * Pm a)
      = Pm a * (Matrix.diagonal (dd K (a, b)) * (Pm a * Pm a) * Matrix.diagonal (dd K (a, !b))) * Pm a := by
    simp only [Matrix.mul_assoc]
  simp only
  rw [e, Pm_sq, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have : (fun i => dd K (a, b) i * dd K (a, !b) i) = fun _ => 1 := by
    ext i
    fin_cases a <;> cases b <;> fin_cases i <;> simp [dd] <;> field_simp
  rw [this, Matrix.diagonal_one, Matrix.mul_one, Pm_sq]

def Mt_det (l : Lt) : (Mt K l).det = 1 := by
  have hK0 : K ≠ 0 := by intro h; subst h; norm_num at hK
  unfold Mt
  have e : (Pm l.1).det * (Pm l.1).det = 1 := by rw [← Matrix.det_mul, Pm_sq, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, e, one_mul, Fin.prod_univ_three]
  obtain ⟨a, b⟩ := l
  fin_cases a <;> cases b <;> simp [dd] <;> field_simp

def wm_one (x : Wd) (hx : Red x) : 1 ≤ fr (wm K x) := by
  rcases x with _ | ⟨l, x⟩
  · have := le_fr (wm K []) 0 0
    simpa [wm] using this
  · have h := wm_low hK (l :: x) hx
    have hp : ∀ y, 1 ≤ pt K y := by
      intro y
      induction y with
      | nil => simp [pt]
      | cons m y ih =>
        have : pt K (m :: y) = tau K m / 4 * pt K y := by simp [pt]
        rw [this]
        have : 4 ≤ tau K m := by unfold tau; split_ifs <;> nlinarith [sq_nonneg K, mul_self_nonneg (K-1), pow_pos (show 0 < K by linarith) 3, pow_le_pow_left₀ (by norm_num) hK 3]
        nlinarith
    have h1 : pt K (l :: x) = tau K l / 4 * pt K x := by simp [pt]
    have h2 : 24 ≤ tau K l := by unfold tau; split_ifs <;> nlinarith [pow_le_pow_left₀ (by norm_num) hK 3]
    rw [h1] at h
    nlinarith [hp x]

end

/-! Zariski closure -/

noncomputable def pe (M : M3) (p : MvPolynomial (Fin 3 × Fin 3) ℝ) : ℝ :=
  MvPolynomial.eval (fun ij : Fin 3 × Fin 3 => M ij.1 ij.2) p

def pe_cont (p : MvPolynomial (Fin 3 × Fin 3) ℝ) : Continuous fun M : M3 => pe M p := by
  unfold pe
  refine (MvPolynomial.continuous_eval p).comp ?_
  exact continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1)

def pe_sub (A B : M3) (p : MvPolynomial (Fin 3 × Fin 3) ℝ) :
    ∃ q, ∀ M : M3, pe M q = pe (A * M * B) p := by
  refine ⟨MvPolynomial.aeval (fun ij : Fin 3 × Fin 3 => ∑ l, (∑ k, MvPolynomial.C (A ij.1 k) *
    MvPolynomial.X (k, l)) * MvPolynomial.C (B l ij.2)) p, fun M => ?_⟩
  unfold pe
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, hp]; simp [Matrix.mul_apply]

def Cl (G : Set M3) : Set M3 := {M | ∀ p, (∀ g ∈ G, pe g p = 0) → pe M p = 0}

def sub_Cl (G : Set M3) : G ⊆ Cl G := fun g hg p hp => hp g hg

def Cl_mul {G : Set M3} (hG : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G) {M N : M3} (hM : M ∈ Cl G) (hN : N ∈ Cl G) :
    M * N ∈ Cl G := by
  intro p hp
  have h1 : ∀ g ∈ G, pe (g * N) p = 0 := by
    intro g hg
    obtain ⟨q, hq⟩ := pe_sub g 1 p
    have := hN q (fun h hh => by rw [hq]; simpa using hp _ (hG g hg h hh))
    rw [hq] at this; simpa using this
  obtain ⟨q, hq⟩ := pe_sub 1 N p
  have := hM q (fun h hh => by rw [hq]; simpa using h1 h hh)
  rw [hq] at this; simpa using this

def Cl_closed (G : Set M3) : IsClosed (Cl G) := by
  have : Cl G = ⋂ p, ⋂ _ : (∀ g ∈ G, pe g p = 0), {M | pe M p = 0} := by
    ext M; simp [Cl]
  rw [this]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (pe_cont p) continuous_const

def lagr {ι : Type} (s : Finset ι) (c v : ι → ℝ) (φ : ℝ → ℝ)
    (h : ∀ n : ℕ, ∑ i ∈ s, c i * v i ^ n = 0) : ∑ i ∈ s, c i * φ (v i) = 0 := by
  classical
  set P := Lagrange.interpolate (s.image v) id φ with hP
  have hev : ∀ i ∈ s, P.eval (v i) = φ (v i) := by
    intro i hi
    exact Lagrange.eval_interpolate_at_node (v := id) φ (fun _ _ _ _ h => h) (Finset.mem_image_of_mem v hi)
  calc ∑ i ∈ s, c i * φ (v i) = ∑ i ∈ s, c i * P.eval (v i) :=
        Finset.sum_congr rfl fun i hi => by rw [hev i hi]
    _ = ∑ i ∈ s, ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (c i * v i ^ k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← Finset.mul_sum, h k, mul_zero]

def two_three {a b a' b' : ℕ} (h : 2 ^ a * 3 ^ b = 2 ^ a' * 3 ^ b') : a = a' ∧ b = b' := by
  have h2 := congrArg (padicValNat 2) h
  have h3 := congrArg (padicValNat 3) h
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have e23 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  have e32 : padicValNat 3 2 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by positivity) (by positivity)] at h2 h3
  simp only [padicValNat.pow, e23, e32,
    padicValNat_self] at h2 h3
  omega

/-- the full torus of determinant one -/
def Cl_torus {G : Set M3} (e : ℕ) (he : 1 ≤ e) (d : V3)
    (hd : d 0 = 2 ^ e ∧ d 1 = 3 ∧ d 2 * (2 ^ e * 3) = 1)
    (hG : ∀ n : ℕ, Matrix.diagonal (fun i => d i ^ n) ∈ G) (D : V3) (hD : D 0 * D 1 * D 2 = 1) :
    Matrix.diagonal D ∈ Cl G := by
  classical
  intro p hp
  -- value of a monomial on a diagonal
  let mv : V3 → ((Fin 3 × Fin 3) →₀ ℕ) → ℝ := fun f m => ∏ ij : Fin 3 × Fin 3, (Matrix.diagonal f ij.1 ij.2) ^ m ij
  have hpe : ∀ f, pe (Matrix.diagonal f) p = ∑ m ∈ p.support, p.coeff m * mv f m := by
    intro f; unfold pe; rw [MvPolynomial.eval_eq']
  have hmv : ∀ f m, mv f m = (if ∀ i j, i ≠ j → m (i, j) = 0 then 1 else 0) *
      (f 0 ^ m (0, 0) * f 1 ^ m (1, 1) * f 2 ^ m (2, 2)) := by
    intro f m
    simp only [mv]
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_three]
    split_ifs with h
    · simp [h 0 1 (by decide), h 0 2 (by decide), h 1 0 (by decide), h 1 2 (by decide), h 2 0 (by decide), h 2 1 (by decide)]
    · push Not at h
      obtain ⟨i, j, hij, hm⟩ := h
      fin_cases i <;> fin_cases j <;> simp at hij hm <;> simp [hm]
  set gd : ((Fin 3 × Fin 3) →₀ ℕ) → ℝ := fun m => if ∀ i j, i ≠ j → m (i, j) = 0 then 1 else 0
  let v : ((Fin 3 × Fin 3) →₀ ℕ) → ℝ := fun m => d 0 ^ m (0, 0) * d 1 ^ m (1, 1) * d 2 ^ m (2, 2)
  let u : ((Fin 3 × Fin 3) →₀ ℕ) → ℝ := fun m => D 0 ^ m (0, 0) * D 1 ^ m (1, 1) * D 2 ^ m (2, 2)
  have hinj : ∀ m m', v m = v m' → u m = u m' := by
    intro m m' h
    simp only [v, u] at h ⊢
    obtain ⟨h0, h1, h2⟩ := hd
    have hd2 : d 2 = ((2:ℝ) ^ e * 3)⁻¹ := eq_inv_of_mul_eq_one_left h2
    rw [h0, h1, hd2, inv_pow, inv_pow] at h
    field_simp at h
    have hN : (2:ℕ) ^ (e * (m (0,0) + m' (2,2))) * 3 ^ (m (1,1) + m' (2,2)) =
        2 ^ (e * (m' (0,0) + m (2,2))) * 3 ^ (m' (1,1) + m (2,2)) := by
      have : (2:ℝ) ^ (e * (m (0,0) + m' (2,2))) * 3 ^ (m (1,1) + m' (2,2)) =
        2 ^ (e * (m' (0,0) + m (2,2))) * 3 ^ (m' (1,1) + m (2,2)) := by
        simp only [pow_add, mul_add, pow_mul, mul_pow] at h ⊢
        linarith
      exact_mod_cast this
    obtain ⟨a, b⟩ := two_three hN
    have a' := Nat.eq_of_mul_eq_mul_left (by omega) a
    -- multiply
    have hD0 : D 0 ≠ 0 := by rintro h; rw [h] at hD; simp at hD
    have hD1 : D 1 ≠ 0 := by rintro h; rw [h] at hD; simp at hD
    have hD2 : D 2 = (D 0 * D 1)⁻¹ := eq_inv_of_mul_eq_one_right hD
    rw [hD2, inv_pow, inv_pow]
    field_simp
    have e1 : D 0 ^ (m (0,0) + m' (2,2)) * D 1 ^ (m (1,1) + m' (2,2)) =
      D 0 ^ (m' (0,0) + m (2,2)) * D 1 ^ (m' (1,1) + m (2,2)) := by rw [a', b]
    simp only [pow_add, mul_pow] at e1 ⊢
    linarith
  have hφ : ∃ φ : ℝ → ℝ, ∀ m, φ (v m) = u m := by
    refine ⟨fun x => if h : ∃ m, v m = x then u h.choose else 0, fun m => ?_⟩
    have h : ∃ m', v m' = v m := ⟨m, rfl⟩
    simp only [dif_pos h]
    exact hinj _ _ h.choose_spec
  obtain ⟨φ, hφ⟩ := hφ
  have := lagr p.support (fun m => p.coeff m * gd m) v φ (by
    intro n
    have h1 := hp _ (hG n)
    rw [hpe] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hmv]
    simp only [v, gd]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm n, mul_comm n, mul_comm n, mul_assoc])
  rw [hpe, ← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hmv, hφ]; simp only [u, gd]; ring

/-- transvections from a conjugated torus -/
def Cl_transv {G : Set M3} (hG : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G)
    (hT : ∀ D : V3, D 0 * D 1 * D 2 = 1 → Matrix.diagonal D ∈ Cl G) (A A' : M3) (hAA : A * A' = 1)
    (hC : ∀ D : V3, D 0 * D 1 * D 2 = 1 → A * Matrix.diagonal D * A' ∈ Cl G)
    (hX : ∀ i k, i ≠ k → A i 0 * A' 0 k - A i 1 * A' 1 k ≠ 0)
    (i k : Fin 3) (hik : i ≠ k) (σ : ℝ) : Matrix.transvection i k σ ∈ Cl G := by
  set X := A i 0 * A' 0 k - A i 1 * A' 1 k with hXd
  have hX0 : X ≠ 0 := hX i k hik
  set σ' := σ / X with hσ'
  let a : Fin 3 → ℕ := fun j => if j = i then 0 else if j = k then 2 else 1
  let a' : Fin 3 → ℕ := fun j => if j = i then 2 else if j = k then 0 else 1
  have haa : ∀ r, a r + a' r = 2 := by intro r; simp only [a, a']; split_ifs <;> rfl
  have haz : ∀ r s, ¬ (r = i ∧ s = k) → a r + a' s ≠ 0 := by
    intro r s h; simp only [a, a']; split_ifs <;> simp_all
  let F : ℝ → M3 := fun ε r s => (if r = s then 1 else 0) + ε ^ (a r + a' s) *
    (σ' * (A r 0 * A' 0 s) - σ' * (1 + σ' * ε ^ 2)⁻¹ * (A r 1 * A' 1 s))
  have hF0 : F 0 = Matrix.transvection i k σ := by
    ext r s
    simp only [F, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases h : r = i ∧ s = k
    · obtain ⟨rfl, rfl⟩ := h
      have : a r + a' s = 0 := by simp [a, a', hik.symm]
      rw [this]
      simp
      rw [hσ', ← mul_sub, ← hXd, div_mul_cancel₀ _ hX0]
    · have h' : ¬ (i = r ∧ k = s) := fun hh => h ⟨hh.1.symm, hh.2.symm⟩
      rw [zero_pow (haz r s h), if_neg h']; simp
  have hden : ∀ᶠ ε : ℝ in 𝓝 0, 1 + σ' * ε ^ 2 ≠ 0 := by
    have : Continuous fun ε : ℝ => 1 + σ' * ε ^ 2 := by fun_prop
    exact this.continuousAt.eventually_ne (by simp)
  have hcont : ContinuousAt F 0 := by
    refine continuousAt_pi.2 fun r => continuousAt_pi.2 fun s => ?_
    have hc : ContinuousAt (fun ε : ℝ => (1 + σ' * ε ^ 2)⁻¹) 0 := by
      refine ContinuousAt.inv₀ (by fun_prop) (by simp)
    simp only [F]
    fun_prop
  have hmem : ∀ᶠ ε : ℝ in 𝓝[≠] 0, F ε ∈ Cl G := by
    filter_upwards [hden.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε0
    have hε0 : ε ≠ 0 := hε0
    let m : V3 := fun j => ε ^ a j * ε⁻¹
    let m' : V3 := fun j => ε ^ a' j * ε⁻¹
    have hm : m 0 * m 1 * m 2 = 1 ∧ m' 0 * m' 1 * m' 2 = 1 := by
      simp only [m, m', a, a']
      clear_value σ'
      fin_cases i <;> fin_cases k <;> simp at hik <;> simp <;> field_simp <;> simp
    have h1 := Cl_mul hG (Cl_mul hG (hT m hm.1)
      (hC ![1 + σ' * ε ^ 2, (1 + σ' * ε ^ 2)⁻¹, 1] (by simp [hε]))) (hT m' hm.2)
    convert h1 using 1
    have hAA' : ∀ r s, A r 0 * A' 0 s + A r 1 * A' 1 s + A r 2 * A' 2 s = if r = s then 1 else 0 := by
      intro r s
      have := congrFun (congrFun hAA r) s
      rwa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at this
    ext r s
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hmid : (A * Matrix.diagonal (![1 + σ' * ε ^ 2, (1 + σ' * ε ^ 2)⁻¹, 1] : V3) * A' : M3) r s =
        (if r = s then 1 else 0) + ε ^ 2 * (σ' * (A r 0 * A' 0 s) -
          σ' * (1 + σ' * ε ^ 2)⁻¹ * (A r 1 * A' 1 s)) := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, ← hAA' r s]
      simp only [Matrix.mul_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
    rw [hmid]
    simp only [F, m, m']
    generalize σ' * (A r 0 * A' 0 s) - σ' * (1 + σ' * ε ^ 2)⁻¹ * (A r 1 * A' 1 s) = y
    have e1 : ε ^ a r * ε⁻¹ * ((if r = s then (1:ℝ) else 0) + ε ^ 2 * y) * (ε ^ a' s * ε⁻¹) =
        ε ^ (a r + a' s) * (ε ^ 2)⁻¹ * (if r = s then (1:ℝ) else 0) + ε ^ (a r + a' s) * y := by
      rw [pow_add]; field_simp
    rw [e1]
    by_cases hrs : r = s
    · subst hrs
      rw [haa]; simp [hε0]
    · simp [hrs]
  have hlim : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [← hF0]
  exact (Cl_closed G).mem_of_tendsto hlim hmem

def Cl_SL {G : Set M3} (hG : ∀ a ∈ G, ∀ b ∈ G, a * b ∈ G)
    (hT : ∀ D : V3, D 0 * D 1 * D 2 = 1 → Matrix.diagonal D ∈ Cl G)
    (hV : ∀ i k, i ≠ k → ∀ σ : ℝ, Matrix.transvection i k σ ∈ Cl G) (M : M3) (hM : M.det = 1) :
    M ∈ Cl G := by
  have h1 : (1 : M3) ∈ Cl G := by
    have := hT (fun _ => 1) (by simp)
    rwa [Matrix.diagonal_one] at this
  obtain ⟨L, L', D, rfl⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hL : ∀ L : List (Matrix.TransvectionStruct (Fin 3) ℝ),
      (L.map Matrix.TransvectionStruct.toMatrix).prod ∈ Cl G := by
    intro L
    induction L with
    | nil => simpa using h1
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons]
      exact Cl_mul hG (hV t.i t.j t.hij t.c) ih
  refine Cl_mul hG (Cl_mul hG (hL L) (hT D ?_)) (hL L')
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod,
    Matrix.TransvectionStruct.det_toMatrix_prod, Matrix.det_diagonal, Fin.prod_univ_three] at hM
  simpa using hM

def cube (d : ℝ) : ∃ r : ℝ, r ^ 3 = d := by
  rcases le_total 0 d with h | h
  · exact ⟨d ^ ((1:ℝ)/3), by rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num⟩
  · refine ⟨-(-d) ^ ((1:ℝ)/3), ?_⟩
    have : ((-d) ^ ((1:ℝ)/3)) ^ 3 = -d := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [neg_pow, this]; norm_num

def Cl_GL {G : Set M3} (t : ℝ) (ht : t ≠ 0)
    (hs : ∀ M : M3, M.det = 1 → ∀ n : ℕ, Real.exp (t * n) • M ∈ Cl G) (M : M3) (hM : M.det ≠ 0) :
    M ∈ Cl G := by
  intro p hp
  obtain ⟨r, hr⟩ := cube M.det
  have hr0 : r ≠ 0 := by rintro rfl; apply hM; rw [← hr]; norm_num
  set y : M3 := r⁻¹ • M with hy
  have hyd : y.det = 1 := by
    rw [hy, Matrix.det_smul, ← hr]; simp [hr0]
  let q : Polynomial ℝ := MvPolynomial.aeval (fun ij : Fin 3 × Fin 3 => Polynomial.C (y ij.1 ij.2) * Polynomial.X) p
  have hq : ∀ x, q.eval x = pe (x • y) p := by
    intro x
    simp only [q, pe]
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p n hp => simp only [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_C, Polynomial.eval_X, Matrix.smul_apply, smul_eq_mul]; ring
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono (s := Set.range fun n : ℕ => Real.exp (t * n)) ?_ (Set.infinite_range_of_injective ?_)
    · rintro _ ⟨n, rfl⟩
      change q.eval _ = 0
      rw [hq]; exact hs y hyd n p hp
    · intro a b h
      have := Real.exp_injective h
      have := mul_left_cancel₀ ht this
      exact_mod_cast this
  have := hq r
  rw [hq0] at this
  simp only [Polynomial.eval_zero, hy, smul_smul, mul_inv_cancel₀ hr0, one_smul] at this
  exact this.symm

/-! numeric part -/

noncomputable def Om (W : Lt → ℝ) (x : Wd) : ℝ := (x.map W).prod

noncomputable def Pr (W : Lt → ℝ) : ℕ → Lt → ℝ
  | 0, _ => 1
  | n + 1, l => ∑ m : Lt, if (l.1 = m.1 → l.2 = m.2) then W m * Pr W n m else 0

def sum_words_succ (n : ℕ) (F : Wd → ℝ) :
    ∑ x ∈ words (n + 1), F x = ∑ m : Lt, ∑ x ∈ words n, F (m :: x) := by
  have h : words (n + 1) = (Finset.univ ×ˢ words n).image (fun p : Lt × Wd => p.1 :: p.2) := by
    ext x
    simp only [mem_words, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · intro hx
      cases x with
      | nil => simp at hx
      | cons a x => exact ⟨a.1, a.2, x, by simpa using hx, rfl⟩
    · rintro ⟨a, b, y, h, rfl⟩; simp [h]
  rw [h, Finset.sum_image, Finset.sum_product]
  rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
  simp only [List.cons.injEq] at h
  rw [h.1, h.2]

def sum_Pr (W : Lt → ℝ) (n : ℕ) (l : Lt) :
    ∑ x ∈ words n, (if Red (l :: x) then Om W x else 0) = Pr W n l := by
  induction n generalizing l with
  | zero =>
    have : words 0 = {[]} := by
      ext x; rw [mem_words]; simp
    rw [this]
    have hr : Red [l] := FreeGroup.IsReduced.singleton
    simp [hr, Pr, Om]
  | succ n ih =>
    rw [sum_words_succ, Pr]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∀ x, (if Red (l :: m :: x) then Om W (m :: x) else 0) =
        if (l.1 = m.1 → l.2 = m.2) then W m * (if Red (m :: x) then Om W x else 0) else 0 := by
      intro x
      have : Red (l :: m :: x) ↔ (l.1 = m.1 → l.2 = m.2) ∧ Red (m :: x) := FreeGroup.isReduced_cons_cons
      simp only [this, Om, List.map_cons, List.prod_cons]
      split_ifs <;> simp_all
    simp_rw [h1]
    split_ifs
    · rw [← Finset.mul_sum, ih]
    · simp

def Pr_nonneg (W : Lt → ℝ) (hW : ∀ l, 0 ≤ W l) (n : ℕ) (l : Lt) : 0 ≤ Pr W n l := by
  induction n generalizing l with
  | zero => simp [Pr]
  | succ n ih =>
    rw [Pr]
    refine Finset.sum_nonneg fun m _ => ?_
    split_ifs
    · exact mul_nonneg (hW m) (ih m)
    · exact le_rfl

def Pr_up (W xi : Lt → ℝ) (hW : ∀ l, 0 ≤ W l) (hxi : ∀ l, 1 ≤ xi l) (θ : ℝ) (hθ : 0 ≤ θ)
    (h : ∀ l : Lt, ∑ m : Lt, (if (l.1 = m.1 → l.2 = m.2) then W m * xi m else 0) ≤ θ * xi l) (n : ℕ) (l : Lt) :
    Pr W n l ≤ θ ^ n * xi l := by
  induction n generalizing l with
  | zero => simpa [Pr] using hxi l
  | succ n ih =>
    rw [Pr]
    calc _ ≤ ∑ m : Lt, θ ^ n * (if (l.1 = m.1 → l.2 = m.2) then W m * xi m else 0) := by
          refine Finset.sum_le_sum fun m _ => ?_
          split_ifs
          · calc _ ≤ W m * (θ ^ n * xi m) := mul_le_mul_of_nonneg_left (ih m) (hW m)
              _ = _ := by ring
          · simp
      _ = θ ^ n * ∑ m : Lt, (if (l.1 = m.1 → l.2 = m.2) then W m * xi m else 0) := by rw [Finset.mul_sum]
      _ ≤ θ ^ n * (θ * xi l) := by gcongr; exact h l
      _ = _ := by ring

def Pr_dn (W xi : Lt → ℝ) (hW : ∀ l, 0 ≤ W l) (ε : ℝ) (hε : 0 ≤ ε) (hxi : ∀ l, ε * xi l ≤ 1)
    (h : ∀ l : Lt, xi l ≤ ∑ m : Lt, (if (l.1 = m.1 → l.2 = m.2) then W m * xi m else 0)) (n : ℕ) (l : Lt) :
    ε * xi l ≤ Pr W n l := by
  induction n generalizing l with
  | zero => simpa [Pr] using hxi l
  | succ n ih =>
    rw [Pr]
    calc ε * xi l ≤ ε * ∑ m : Lt, (if (l.1 = m.1 → l.2 = m.2) then W m * xi m else 0) := by
          gcongr; exact h l
      _ = ∑ m : Lt, (if (l.1 = m.1 → l.2 = m.2) then W m * (ε * xi m) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun m _ => ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left (ih m) (hW m)
          · exact le_rfl

def sum_Lt (F : Lt → ℝ) : ∑ m : Lt, F m = F (0, true) + F (0, false) + (F (1, true) + F (1, false)) := by
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two]

section
variable {nm : Wd → ℝ} {c : ℝ} (H : QM nm c)
include H

def num_conv (u s C : ℝ) (hC : 0 ≤ C) (W xi : Lt → ℝ) (hW : ∀ l, 0 ≤ W l) (hxi : ∀ l, 1 ≤ xi l) (θ : ℝ) (hθ : 0 ≤ θ)
    (hθ1 : θ < 1)
    (h : ∀ l : Lt, ∑ m : Lt, (if (l.1 = m.1 → l.2 = m.2) then W m * xi m else 0) ≤ θ * xi l)
    (hw : ∀ x, Red x → w nm u s x ≤ C * Om W x) : Z nm u s < ⊤ := by
  set X := ∑ l, xi l with hX
  have hOm : ∀ x, 0 ≤ Om W x := fun x => List.prod_nonneg (by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨l, -, rfl⟩ := ha; exact hW l)
  have hZn : ∀ n, Zn nm n u s ≤ ENNReal.ofReal (C * X * θ ^ n) := by
    intro n
    have h1 : Zn nm n u s = ENNReal.ofReal (∑ x ∈ words n, if Red x then w nm u s x else 0) := by
      unfold Zn
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun x _ => ?_
        unfold wE; split_ifs <;> simp
      · intro x _; split_ifs
        · exact (wpos H u s x).le
        · exact le_rfl
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ∑ x ∈ words n, ∑ l : Lt, C * (if Red (l :: x) then Om W x else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hnn : ∀ l : Lt, 0 ≤ C * (if Red (l :: x) then Om W x else 0) := by
            intro l; split_ifs
            · exact mul_nonneg hC (hOm x)
            · simp
          split_ifs with hx
          · have hl : ∃ l : Lt, Red (l :: x) := by
              cases x with
              | nil => exact ⟨(0, true), FreeGroup.IsReduced.singleton⟩
              | cons a x => exact ⟨a, FreeGroup.isReduced_cons_cons.2 ⟨fun _ => rfl, hx⟩⟩
            obtain ⟨l, hl⟩ := hl
            refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnn l) (Finset.mem_univ l))
            rw [if_pos hl]; exact hw x hx
          · exact Finset.sum_nonneg fun l _ => hnn l
      _ = C * ∑ l : Lt, Pr W n l := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum, sum_Pr]
      _ ≤ C * ∑ l : Lt, θ ^ n * xi l := by
          gcongr with l _; exact Pr_up W xi hW hxi θ hθ h n l
      _ = _ := by rw [← Finset.mul_sum]; ring
  rw [Z_eq]
  refine (ENNReal.tsum_le_tsum hZn).trans_lt ?_
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun l _ => by linarith [hxi l]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    ((summable_geometric_of_lt_one hθ hθ1).mul_left _)]
  exact ENNReal.ofReal_lt_top

def num_div (s C : ℝ) (hC : 0 < C) (W xi : Lt → ℝ) (hW : ∀ l, 0 ≤ W l) (ε : ℝ) (hε : 0 < ε)
    (hxi : ∀ l, ε * xi l ≤ 1) (hx0 : 0 < xi (0, true))
    (h : ∀ l : Lt, xi l ≤ ∑ m : Lt, (if (l.1 = m.1 → l.2 = m.2) then W m * xi m else 0))
    (hw : ∀ x, Red x → C * Om W x ≤ w nm 0 s x) : ¬ Z nm 0 s < ⊤ := by
  intro hZ
  have ht := Zn_tendsto hZ
  have hge : ∀ n, ENNReal.ofReal (C * (ε * xi (0, true))) ≤ Zn nm n 0 s := by
    intro n
    have h1 : Zn nm n 0 s = ENNReal.ofReal (∑ x ∈ words n, if Red x then w nm 0 s x else 0) := by
      unfold Zn
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun x _ => ?_
        unfold wE; split_ifs <;> simp
      · intro x _; split_ifs
        · exact (wpos H 0 s x).le
        · exact le_rfl
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C * (ε * xi (0, true)) ≤ C * Pr W n (0, true) := by
          gcongr; exact Pr_dn W xi hW ε hε.le hxi h n _
      _ = ∑ x ∈ words n, C * (if Red ((0, true) :: x) then Om W x else 0) := by
          rw [← sum_Pr, Finset.mul_sum]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hr : Red ((0, true) :: x)
          · have hr' : Red x := red_right (x := [(0, true)]) hr
            rw [if_pos hr, if_pos hr']; exact hw x hr'
          · rw [if_neg hr, mul_zero]; split_ifs
            · exact (wpos H 0 s x).le
            · exact le_rfl
  have := ge_of_tendsto' ht hge
  rw [le_zero_iff, ENNReal.ofReal_eq_zero] at this
  have : 0 < C * (ε * xi (0, true)) := by positivity
  linarith

end

def QMfr {K : ℝ} (hK : 10000 ≤ K) : QM (fun x => fr (wm K x)) (1 / 13824) where
  cpos := by norm_num
  pos x := by
    have hd : (wm K x).det = 1 := by
      induction x with
      | nil => simp [wm]
      | cons l x ih =>
        have : wm K (l :: x) = Mt K l * wm K x := by simp [wm]
        rw [this, Matrix.det_mul, ih, Mt_det hK, one_mul]
    rcases (fr_nonneg (wm K x)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : wm K x = 0 := by
        ext i j
        have := le_fr (wm K x) i j
        rw [← h] at this
        exact abs_nonpos_iff.1 this
      rw [this] at hd
      simp at hd
  one x hx := wm_one hK x hx
  sub x y := by rw [wm_append]; exact fr_mul _ _
  sup x y h := wm_sup hK x y h

def elo (l : Lt) : ℕ := if l = (0, true) then 1499 else 999
def eup (l : Lt) : ℕ := if l = (0, true) then 1501 else 1001
def ew (l : Lt) : ℕ := if l.1 = 0 then 1249 else 999

def zpowers {z p : ℝ} (hz : z = 999 / 1000) (hp : p = z ^ 250) : 0.77867 < p ∧ p < 0.77872 := by
  subst hz; subst hp; norm_num

def numeric {B K : ℝ} (hB : B = 32) (hKB : K = B ^ 500) (hK : 10000 ≤ K) :
    ∃ s u, 0 < s ∧ Z (fun x => fr (wm K x)) u s < ⊤ ∧ ¬ Z (fun x => fr (wm K x)) 0 s < ⊤ := by
  have H := QMfr hK
  set nm : Wd → ℝ := fun x => fr (wm K x) with hnm
  have hB0 : 0 < B := by rw [hB]; norm_num
  have hB1 : Real.log B ≠ 0 := by rw [hB]; exact (Real.log_pos (by norm_num)).ne'
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 999 / 1000 := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; norm_num
  set s := -Real.log z / Real.log B with hs
  have hspos : 0 < s := by
    refine div_pos ?_ (by rw [hB]; exact Real.log_pos (by norm_num))
    have : Real.log z < 0 := Real.log_neg hz0 (by rw [hz]; norm_num)
    linarith
  have hBz : B ^ (-s) = z := by
    rw [Real.rpow_def_of_pos hB0, hs]
    have : Real.log B * -(-Real.log z / Real.log B) = Real.log z := by field_simp
    rw [this, Real.exp_log hz0]
  have hBn : ∀ n : ℕ, (B ^ n) ^ (-s) = z ^ n := by
    intro n
    rw [← hBz, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le, mul_comm, Real.rpow_mul hB0.le, Real.rpow_natCast]
  have hK3 : K ^ 3 = B ^ 1500 := by rw [hKB, ← pow_mul]
  have hK2 : K ^ 2 = B ^ 1000 := by rw [hKB, ← pow_mul]
  have hlo : ∀ l, B ^ elo l ≤ tau K l / 4 := by
    intro l
    have p1 : 0 < B ^ 1499 := by positivity
    have p2 : 0 < B ^ 999 := by positivity
    have q1 : B ^ 1500 = B ^ 1499 * 32 := by rw [← hB]; exact pow_succ B 1499
    have q2 : B ^ 1000 = B ^ 999 * 32 := by rw [← hB]; exact pow_succ B 999
    obtain ⟨a, b⟩ := l
    fin_cases a <;> cases b <;> simp [elo, tau, hK3, hK2, q1, q2] <;> linarith
  have hup : ∀ l, 6 * tau K l ≤ B ^ eup l := by
    intro l
    have p1 : 0 < B ^ 1500 := by positivity
    have p2 : 0 < B ^ 1000 := by positivity
    have q1 : B ^ 1501 = B ^ 1500 * 32 := by rw [← hB]; exact pow_succ B 1500
    have q2 : B ^ 1001 = B ^ 1000 * 32 := by rw [← hB]; exact pow_succ B 1000
    obtain ⟨a, b⟩ := l
    fin_cases a <;> cases b <;> simp [eup, tau, hK3, hK2, q1, q2] <;> linarith
  -- powers of z
  obtain ⟨p, hp⟩ : ∃ p, p = z ^ 250 := ⟨_, rfl⟩
  obtain ⟨pl, pu⟩ := zpowers hz hp
  have hp0 : 0 < p := by linarith
  have l4 : (0.77867:ℝ) ^ 4 ≤ p ^ 4 := pow_le_pow_left₀ (by norm_num) pl.le 4
  have l6 : (0.77867:ℝ) ^ 6 ≤ p ^ 6 := pow_le_pow_left₀ (by norm_num) pl.le 6
  have u4 : p ^ 4 ≤ (0.77872:ℝ) ^ 4 := pow_le_pow_left₀ hp0.le pu.le 4
  have u5 : p ^ 5 ≤ (0.77872:ℝ) ^ 5 := pow_le_pow_left₀ hp0.le pu.le 5
  have z1501 : z ^ 1501 = p ^ 6 * (999 / 1000) := by rw [hp, ← pow_mul, ← hz]; exact pow_succ z 1500
  have z1001 : z ^ 1001 = p ^ 4 * (999 / 1000) := by rw [hp, ← pow_mul, ← hz]; exact pow_succ z 1000
  have z1249 : z ^ 1249 * (999 / 1000) = p ^ 5 := by rw [hp, ← pow_mul, ← hz]; exact (pow_succ z 1249).symm
  have z999 : z ^ 999 * (999 / 1000) = p ^ 4 := by rw [hp, ← pow_mul, ← hz]; exact (pow_succ z 999).symm
  have a1 : 0.2225 ≤ z ^ 1501 := by rw [z1501]; norm_num at l6 ⊢; linarith
  have a2 : 0.3672 ≤ z ^ 1001 := by rw [z1001]; norm_num at l4 ⊢; linarith
  have a3 : z ^ 1249 ≤ 0.2868 := by norm_num at u5 z1249 ⊢; linarith
  have a4 : z ^ 999 ≤ 0.3683 := by norm_num at u4 z999 ⊢; linarith
  refine ⟨s, -s * (250 * Real.log B), hspos, ?_, ?_⟩
  · refine num_conv H _ s (6 ^ s) (by positivity) (fun l => z ^ ew l)
      (fun l => if l.1 = 0 then 3.5 else 3.26) (fun l => by positivity)
      (fun l => by split_ifs <;> norm_num) 0.99 (by norm_num) (by norm_num) ?_ ?_
    · intro l
      rw [sum_Lt]
      obtain ⟨a, b⟩ := l
      fin_cases a <;> cases b <;> simp [ew] <;> norm_num at a3 a4 ⊢ <;> linarith
    · intro x hx
      have h1 := wm_low hK x hx
      have h2 : B ^ ((x.map elo).sum) ≤ pt K x := by
        clear h1 hx
        induction x with
        | nil => simp [pt]
        | cons l x ih =>
          simp only [List.map_cons, List.sum_cons, pt, List.prod_cons, pow_add] at ih ⊢
          exact mul_le_mul (hlo l) ih (by positivity) (by have := (tau_pos hK l).le; positivity)
      have h3 : nm x ^ (-s) ≤ (B ^ ((x.map elo).sum) / 6) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by simp only [hnm]; linarith) (by linarith)
      rw [Real.div_rpow (by positivity) (by norm_num), hBn, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 6), div_inv_eq_mul] at h3
      have h4 : Real.exp (-(-s * (250 * Real.log B)) * chi x) = z ^ (-250 * chi x) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos hz0]
        congr 1
        have : Real.log z = -s * Real.log B := by rw [hs]; field_simp
        rw [this]; push_cast; ring
      unfold w
      rw [h4]
      have h5 : z ^ (-250 * chi x) * z ^ ((x.map elo).sum) = Om (fun l => z ^ ew l) x := by
        clear h1 h2 h3 h4 hx
        induction x with
        | nil => simp [Om, chi_nil]
        | cons l x ih =>
          simp only [Om, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
          rw [← ih, chi_cons, mul_add, zpow_add₀ hz0.ne', pow_add]
          have : z ^ (-250 * ch l) * z ^ elo l = z ^ ew l := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hz0.ne']
            congr 1
            obtain ⟨a, b⟩ := l
            fin_cases a <;> cases b <;> simp [ch, elo, ew]
          rw [← this]; ring
      calc z ^ (-250 * chi x) * nm x ^ (-s) ≤ z ^ (-250 * chi x) * (z ^ ((x.map elo).sum) * 6 ^ s) := by
            gcongr
        _ = 6 ^ s * (z ^ (-250 * chi x) * z ^ ((x.map elo).sum)) := by ring
        _ = _ := by rw [h5]
  · refine num_div H s (2 ^ (-s)) (by positivity) (fun l => z ^ eup l)
      (fun l => if l = (0, true) then 2.55 else if l = (0, false) then 3.15 else 2.722) (fun l => by positivity)
      (1/4) (by norm_num) (fun l => by split_ifs <;> norm_num) (by norm_num) ?_ ?_
    · intro l
      rw [sum_Lt]
      obtain ⟨a, b⟩ := l
      fin_cases a <;> cases b <;> simp [eup] <;> norm_num at a1 a2 ⊢ <;> linarith
    · intro x hx
      have h1 := wm_up hK x
      have h2 : (x.map fun l => 6 * tau K l).prod ≤ B ^ ((x.map eup).sum) := by
        clear h1 hx
        induction x with
        | nil => simp
        | cons l x ih =>
          simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add] at ih ⊢
          refine mul_le_mul (hup l) ih (List.prod_nonneg ?_) (by positivity)
          intro a ha; simp only [List.mem_map] at ha; obtain ⟨m, -, rfl⟩ := ha
          have := (tau_pos hK m).le; positivity
      have h3 : (2 * B ^ ((x.map eup).sum)) ^ (-s) ≤ nm x ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (nmpos H x) (by simp only [hnm]; linarith) (by linarith)
      rw [Real.mul_rpow (by norm_num) (by positivity), hBn] at h3
      have h5 : z ^ ((x.map eup).sum) = Om (fun l => z ^ eup l) x := by
        clear h1 h2 h3 hx
        induction x with
        | nil => simp [Om]
        | cons l x ih =>
          simp only [Om, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
          rw [← ih, pow_add]
      unfold w
      rw [← h5]
      simpa using h3

/-! the group -/

abbrev GL3 := Matrix.GeneralLinearGroup (Fin 3) ℝ

noncomputable def gen {K : ℝ} (hK : 10000 ≤ K) (t : ℝ) (i : Fin 2) : GL3 where
  val := Real.exp (t * ch (i, true)) • Mt K (i, true)
  inv := Real.exp (t * ch (i, false)) • Mt K (i, false)
  val_inv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add]
    have : ch (i, false) = -ch (i, true) := by unfold ch; fin_cases i <;> simp
    have h := Mt_mul_inv hK i true
    simp only [Bool.not_true] at h
    rw [this, h]; push_cast; simp
  inv_val := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add]
    have : ch (i, false) = -ch (i, true) := by unfold ch; fin_cases i <;> simp
    have h := Mt_mul_inv hK i false
    simp only [Bool.not_false] at h
    rw [this, h]; push_cast; simp

section
variable {K : ℝ} (hK : 10000 ≤ K) (t : ℝ)

noncomputable def ro : FreeGroup (Fin 2) →* GL3 := FreeGroup.lift (gen hK t)

def ro_mk (L : Wd) : ((ro hK t (FreeGroup.mk L) : GL3) : M3) = Real.exp (t * chi L) • wm K L := by
  unfold ro
  rw [FreeGroup.lift_mk]
  induction L with
  | nil => simp [wm, chi_nil]
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, Units.val_mul, ih]
    have h : ((cond l.2 (gen hK t l.1) (gen hK t l.1)⁻¹ : GL3) : M3) = Real.exp (t * ch l) • Mt K l := by
      obtain ⟨a, b⟩ := l
      cases b <;> rfl
    have e : wm K (l :: L) = Mt K l * wm K L := by simp [wm]
    rw [h, e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, chi_cons]
    push_cast; ring_nf

include hK in
def wm_det (x : Wd) : (wm K x).det = 1 := by
  induction x with
  | nil => simp [wm]
  | cons l x ih =>
    have : wm K (l :: x) = Mt K l * wm K x := by simp [wm]
    rw [this, Matrix.det_mul, ih, Mt_det hK, one_mul]

def fr_smul (a : ℝ) (ha : 0 ≤ a) (M : M3) : fr (a • M) = a * fr M := by
  unfold fr
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

def ro_inj : Function.Injective (ro hK t) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  by_contra hne
  have hw : f.toWord ≠ [] := fun h => hne (FreeGroup.toWord_eq_nil_iff.1 h)
  have hr : Red f.toWord := FreeGroup.isReduced_toWord
  have h1 := ro_mk hK t f.toWord
  rw [FreeGroup.mk_toWord, hf] at h1
  have h2 := congrArg fr h1
  set x := f.toWord
  have hd := congrArg Matrix.det h1
  rw [Matrix.det_smul, wm_det hK] at hd
  have hexp : Real.exp (t * chi x) = 1 := by
    simp at hd
    have h3 : Real.exp (t * chi x) ^ 3 = 1 := by rw [← hd]
    exact (pow_eq_one_iff_of_nonneg (Real.exp_pos _).le (by norm_num)).1 h3
  rw [hexp, one_smul] at h2
  have h3 : fr ((1 : GL3) : M3) ≤ 3 * 1 := fr_le _ 1 one_pos.le (by
    intro i j
    rw [Units.val_one, Matrix.one_apply]; split_ifs <;> simp)
  have h4 := wm_low hK x hr
  have hpt : ∀ y : Wd, 1 ≤ pt K y := by
    intro y
    induction y with
    | nil => simp [pt]
    | cons m y ih =>
      have : pt K (m :: y) = tau K m / 4 * pt K y := by simp [pt]
      rw [this]
      have : 4 ≤ tau K m := by unfold tau; split_ifs <;> nlinarith [pow_le_pow_left₀ (by norm_num) hK 3]
      nlinarith
  rcases hx : x with _ | ⟨l, y⟩
  · exact hw hx
  · rw [hx] at h4 h2
    have : pt K (l :: y) = tau K l / 4 * pt K y := by simp [pt]
    rw [this] at h4
    have : 80 ≤ tau K l := by unfold tau; split_ifs <;> nlinarith [pow_le_pow_left₀ (by norm_num) hK 3]
    nlinarith [hpt y]

noncomputable def Ga : Subgroup GL3 := (ro hK t).range

noncomputable def Na : Subsemigroup GL3 where
  carrier := {g | g ∈ Ga hK t ∧ ((g : GL3) : M3).det = 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [Units.val_mul, Matrix.det_mul, ha', hb', one_mul]

def term_eq (s : ℝ) (f : FreeGroup (Fin 2)) :
    ENNReal.ofReal (S_mo_393324.nrm (ro hK t f) ^ (-s)) = wE (fun x => fr (wm K x)) (s * t) s f.toWord := by
  have hr : Red f.toWord := FreeGroup.isReduced_toWord
  unfold wE w
  rw [if_pos hr]
  congr 1
  have h1 := ro_mk hK t f.toWord
  rw [FreeGroup.mk_toWord] at h1
  have h2 : S_mo_393324.nrm (ro hK t f) = fr ((ro hK t f : GL3) : M3) := rfl
  rw [h2, h1, fr_smul _ (Real.exp_pos _).le, Real.mul_rpow (Real.exp_pos _).le (fr_nonneg _), ← Real.exp_mul]
  congr 2; ring

def ser_le (s : ℝ) : S_mo_393324.series (Ga hK t : Set GL3) s ≤ Z (fun x => fr (wm K x)) (s * t) s := by
  unfold S_mo_393324.series Z
  have hsec : ∀ y : (Ga hK t : Set GL3), ∃ f, ro hK t f = y.1 := fun y => y.2
  choose φ hφ using hsec
  have hi : Function.Injective fun y => (φ y).toWord := by
    intro y z h
    have := FreeGroup.toWord_injective h
    exact Subtype.ext (by rw [← hφ y, ← hφ z, this])
  refine le_trans (ENNReal.tsum_le_tsum fun y => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hi _)
  rw [← hφ y, term_eq]

def A0_le_ser (s : ℝ) : A0 (fun x => fr (wm K x)) s ≤ S_mo_393324.series (Na hK t : Set GL3) s := by
  set nm : Wd → ℝ := fun x => fr (wm K x) with hnm
  unfold A0
  let P : Set Wd := {x | Red x ∧ chi x = 0}
  have hsupp : Function.support (fun x => if chi x = 0 then wE nm 0 s x else 0) ⊆ P := by
    intro x hx
    by_contra hn
    apply hx
    by_cases h : chi x = 0
    · have : ¬ Red x := fun hr => hn ⟨hr, h⟩
      simp [wE, this]
    · simp [h]
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  unfold S_mo_393324.series
  let j : P → (Na hK t : Set GL3) := fun x => ⟨ro hK t (FreeGroup.mk x.1), ⟨⟨_, rfl⟩, by
    have h := ro_mk hK t x.1
    rw [x.2.2] at h
    simp only [Int.cast_zero, mul_zero, Real.exp_zero, one_smul] at h
    rw [h]; exact wm_det hK _⟩⟩
  have hw : ∀ x : P, (FreeGroup.mk x.1).toWord = x.1 := fun x => by
    rw [FreeGroup.toWord_mk]; exact x.2.1.reduce_eq
  have hj : Function.Injective j := by
    intro x y h
    have h1 := ro_inj hK t (congrArg Subtype.val h)
    exact Subtype.ext (by rw [← hw x, ← hw y, h1])
  refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hj _)
  simp only [j]
  rw [term_eq, hw x, if_pos x.2.2, wE_u (s * t), x.2.2]
  simp [hnm]

def not_dense : ¬ S_mo_393324.ZDense (Na hK t : Set GL3) := by
  intro h
  let p : MvPolynomial (Fin 3 × Fin 3) ℝ :=
    (Matrix.of fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin 3 × Fin 3) ℝ)).det - 1
  have hp : ∀ M : M3, MvPolynomial.eval (fun ij : Fin 3 × Fin 3 => M ij.1 ij.2) p = M.det - 1 := by
    intro M
    simp [p, Matrix.det_fin_three]
  have h1 := h p (fun g hg => by rw [hp, hg.2, sub_self])
  let g : GL3 := Matrix.GeneralLinearGroup.mkOfDetNeZero ((2:ℝ) • (1 : M3)) (by simp [Matrix.det_smul])
  have h2 := h1 g
  rw [hp] at h2
  have : ((g : GL3) : M3).det = 8 := by
    change ((2:ℝ) • (1 : M3)).det = 8
    simp [Matrix.det_smul]; norm_num
  rw [this] at h2
  norm_num at h2

def GS : Set M3 := {M | ∃ g ∈ Ga hK t, (g : M3) = M}

def GS_word (x : Wd) : Real.exp (t * chi x) • wm K x ∈ GS hK t :=
  ⟨ro hK t (FreeGroup.mk x), ⟨_, rfl⟩, ro_mk hK t x⟩

def GS_mul : ∀ a ∈ GS hK t, ∀ b ∈ GS hK t, a * b ∈ GS hK t := by
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
  exact ⟨g * h, mul_mem hg hh, by simp⟩

include hK in
def X_ne (i k : Fin 3) : Mt K (0, true) i 0 * Mt K (0, false) 0 k - Mt K (0, true) i 1 * Mt K (0, false) 1 k ≠ 0 := by
  have key : ∀ x y e f : ℝ, |x| ≤ 1 → |y| ≤ 1 → |e| ≤ 1 / 576 → |f| ≤ 1 / 576 →
      |(x + e) * (y + f) - x * y| ≤ 1 / 200 := by
    intro x y e f hx hy he hf
    have e1 : (x + e) * (y + f) - x * y = x * f + e * y + e * f := by ring
    rw [e1]
    have a1 : |x * f| ≤ 1 * (1 / 576) := by rw [abs_mul]; exact mul_le_mul hx hf (abs_nonneg _) zero_le_one
    have a2 : |e * y| ≤ (1 / 576) * 1 := by rw [abs_mul]; exact mul_le_mul he hy (abs_nonneg _) (by norm_num)
    have a3 : |e * f| ≤ (1 / 576) * (1 / 576) := by rw [abs_mul]; exact mul_le_mul he hf (abs_nonneg _) (by norm_num)
    have := abs_add_three (x * f) (e * y) (e * f)
    norm_num at *; linarith
  rw [Mt_eq hK, Mt_eq hK]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have ht := tau_pos hK (0, true)
  have ht' := tau_pos hK (0, false)
  have hev : ∀ l i, |ev l i| ≤ 1 := fun l i => (norm_le_pi_norm (ev l) i).trans (nice_ev l).1
  have hee : ∀ l i j, |ev l i * ev l j| ≤ 1 := fun l i j => by
    rw [abs_mul]; exact mul_le_one₀ (hev l i) (abs_nonneg _) (hev l j)
  have k1 := key _ _ _ _ (hee (0, true) i 0) (hee (0, false) 0 k) (Em_bd hK (0, true) i 0) (Em_bd hK (0, false) 0 k)
  have k2 := key _ _ _ _ (hee (0, true) i 1) (hee (0, false) 1 k) (Em_bd hK (0, true) i 1) (Em_bd hK (0, false) 1 k)
  intro h
  have h' : tau K (0, true) * tau K (0, false) * (((ev (0, true) i * ev (0, true) 0 + Em K (0, true) i 0) *
      (ev (0, false) 0 * ev (0, false) k + Em K (0, false) 0 k)) -
      ((ev (0, true) i * ev (0, true) 1 + Em K (0, true) i 1) *
      (ev (0, false) 1 * ev (0, false) k + Em K (0, false) 1 k))) = 0 := by rw [← h]; ring
  have h2 := (mul_eq_zero.1 h').resolve_left (mul_pos ht ht').ne'
  rw [abs_le] at k1 k2
  have hm : 1 / 50 ≤ |ev (0, true) i * ev (0, true) 0 * (ev (0, false) 0 * ev (0, false) k) -
      ev (0, true) i * ev (0, true) 1 * (ev (0, false) 1 * ev (0, false) k)| := by
    fin_cases i <;> fin_cases k <;> simp [ev] <;> norm_num [abs_div]
  rw [le_abs] at hm
  rcases hm with hm | hm <;> linarith

def dense {e : ℕ} (he : 1 ≤ e) (hKe : K ^ 2 = 2 ^ e) (ht : t ≠ 0) : S_mo_393324.ZDense (Ga hK t : Set GL3) := by
  have hK0 : K ≠ 0 := by intro h; subst h; norm_num at hK
  have hG := GS_mul hK t
  have hb : ∀ n : ℕ, Matrix.diagonal (fun i => dd K (1, true) i ^ n) ∈ GS hK t := by
    intro n
    have h := GS_word hK t (List.replicate n (1, true))
    have h0 : chi (List.replicate n ((1, true) : Lt)) = 0 := by simp [chi, ch]
    rw [h0] at h
    have h1 : wm K (List.replicate n (1, true)) = Matrix.diagonal (fun i => dd K (1, true) i ^ n) := by
      have : Mt K (1, true) = Matrix.diagonal (dd K (1, true)) := by simp [Mt, Pm]
      simp only [wm, List.map_replicate, List.prod_replicate, this, Matrix.diagonal_pow]
      rfl
    rw [h1] at h
    simpa using h
  have hT : ∀ D : V3, D 0 * D 1 * D 2 = 1 → Matrix.diagonal D ∈ Cl (GS hK t) := by
    intro D hD
    refine Cl_torus e he (dd K (1, true)) ⟨?_, ?_, ?_⟩ hb D hD
    · simp [dd, hKe]
    · simp [dd]
    · simp [dd, ← hKe]; field_simp
  have hA := sub_Cl _ (GS_word hK t [(0, true)])
  have hA' := sub_Cl _ (GS_word hK t [(0, false)])
  have hC : ∀ D : V3, D 0 * D 1 * D 2 = 1 →
      Mt K (0, true) * Matrix.diagonal D * Mt K (0, false) ∈ Cl (GS hK t) := by
    intro D hD
    have := Cl_mul hG (Cl_mul hG hA (hT D hD)) hA'
    have e1 : chi [((0, true) : Lt)] = 1 := by simp [chi, ch]
    have e2 : chi [((0, false) : Lt)] = -1 := by simp [chi, ch]
    have e3 : ∀ l, wm K [l] = Mt K l := fun l => by simp [wm]
    rw [e1, e2, e3, e3, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add] at this
    simpa using this
  have hV := fun i k hik σ => Cl_transv hG hT (Mt K (0, true)) (Mt K (0, false)) (Mt_mul_inv hK 0 true) hC
    (fun i k _ => X_ne hK i k) i k hik σ
  have hSL := Cl_SL hG hT hV
  have hs : ∀ M : M3, M.det = 1 → ∀ n : ℕ, Real.exp (t * n) • M ∈ Cl (GS hK t) := by
    intro M hM n
    have h1 := sub_Cl _ (GS_word hK t (List.replicate n (0, true)))
    have h0 : chi (List.replicate n ((0, true) : Lt)) = n := by simp [chi, ch]
    rw [h0] at h1
    set y := wm K (List.replicate n (0, true)) with hy
    have hyd : y.det = 1 := wm_det hK _
    have h2 := Cl_mul hG h1 (hSL (y⁻¹ * M) (by rw [Matrix.det_mul, Matrix.det_nonsing_inv, hyd, hM]; simp))
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rw [hyd]; exact isUnit_one), Matrix.one_mul] at h2
    exact_mod_cast h2
  intro p hp g
  refine Cl_GL t ht hs (g : M3) ?_ p ?_
  · exact (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
  · rintro _ ⟨h, hh, rfl⟩
    exact hp h hh

end

def final : ¬ (type_of% @OMA.S_mo_393324.main) := by
  intro hmain
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 32 := ⟨_, rfl⟩
  obtain ⟨K, hKB⟩ : ∃ K : ℝ, K = B ^ 500 := ⟨_, rfl⟩
  have hK : 10000 ≤ K := by
    rw [hKB]
    calc (10000 : ℝ) ≤ B ^ 3 := by rw [hB]; norm_num
      _ ≤ B ^ 500 := pow_le_pow_right₀ (by rw [hB]; norm_num) (by norm_num)
  have hKe : K ^ 2 = 2 ^ 5000 := by
    rw [hKB, hB, show (32:ℝ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_mul]
  obtain ⟨s1, u1, hs1, hc, hd⟩ := numeric hB hKB hK
  have H := QMfr hK
  obtain ⟨t, ss, h1, h2, h3⟩ := choose_t H ⟨s1, u1, hs1, hc⟩
  have ht : t ≠ 0 := by
    rintro rfl
    apply hd
    have := h1 s1 (h3 s1 u1 hs1 hc)
    simpa using this
  have hsub : (Na hK t : Set GL3) ⊆ (Ga hK t : Set GL3) := fun g hg => hg.1
  have hN : ∀ s ≤ ss, S_mo_393324.series (Na hK t : Set GL3) s = ⊤ := by
    intro s hs
    have := A0_le_ser hK t s
    rw [h2 s hs] at this
    exact top_le_iff.1 this
  have hGs : ∀ s ≤ ss, S_mo_393324.series (Ga hK t : Set GL3) s = ⊤ := by
    intro s hs
    refine top_le_iff.1 ?_
    rw [← hN s hs]
    unfold S_mo_393324.series
    exact ENNReal.tsum_mono_subtype (fun x : GL3 => ENNReal.ofReal (S_mo_393324.nrm x ^ (-s))) hsub
  have hcs : S_mo_393324.convSet (Ga hK t : Set GL3) = Set.Ioi ss := by
    ext s
    constructor
    · intro hs
      by_contra hcon
      have hs' : S_mo_393324.series (Ga hK t : Set GL3) s < ⊤ := hs
      rw [hGs s (not_lt.1 hcon)] at hs'
      exact lt_irrefl _ hs'
    · intro hs
      exact (ser_le hK t s).trans_lt (h1 s hs)
  have hab : S_mo_393324.abscissa (Ga hK t : Set GL3) = ss := by
    unfold S_mo_393324.abscissa
    rw [hcs, csInf_Ioi]
  refine not_dense hK t (hmain 3 (Ga hK t) (Na hK t) (dense hK t (by norm_num) hKe ht) ?_ ?_ hsub ?_)
  · rw [hcs]; exact Set.nonempty_Ioi
  · rw [hab]; exact hGs ss le_rfl
  · rw [hab]; exact hN ss le_rfl

end OMA.Aux393324

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393324.main) := OMA.Aux393324.final
