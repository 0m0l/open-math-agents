import OMAStatements.S_mo_157983

open OMA.S_mo_157983
open scoped lp

namespace OMA.P_mo_157983

noncomputable def ch (a : Sign) : ℝ := if a = 1 then 1 else -1

lemma ch_one : ch 1 = 1 := by simp [ch]

lemma ch_mul (a b : Sign) : ch (a*b) = ch a * ch b := by
  have h : ∀ x y : Sign, x ≠ 1 → y ≠ 1 → x*y = 1 := by decide
  by_cases ha : a = 1
  · simp [ha, ch_one]
  by_cases hb : b = 1
  · simp [hb, ch_one]
  simp [ch, ha, hb, h a b ha hb]

lemma ch_norm (a : Sign) : ‖ch a‖ = 1 := by
  unfold ch
  split <;> simp

noncomputable def act (g : G) (v : V) : V :=
  ⟨fun n => ch (g n) * v n, (lp.memℓp v).norm.mono fun n => by
    rw [norm_mul, ch_norm, one_mul]⟩

lemma act_val (g : G) (v : V) (n : ℕ) : act g v n = ch (g n) * v n := rfl

noncomputable def rho : Representation ℝ G V where
  toFun g :=
    { toFun := act g
      map_add' v w := by
        apply lp.ext; funext n
        change ch (g n) * (v n + w n) = _ 
        simp [lp.coeFn_add, act_val, mul_add]
      map_smul' a v := by
        apply lp.ext; funext n
        change ch (g n) * (a * v n) = a * (ch (g n) * v n)
        ring }
  map_one' := by
    apply LinearMap.ext; intro v
    apply lp.ext; funext n
    change ch 1 * v n = v n
    simp [ch_one]
  map_mul' g h := by
    apply LinearMap.ext; intro v
    apply lp.ext; funext n
    change ch (g n * h n) * v n = ch (g n) * (ch (h n) * v n)
    rw [ch_mul, mul_assoc]

lemma rho_val (g : G) (v : V) (n : ℕ) : rho g v n = ch (g n) * v n := rfl

noncomputable def D : Subrepresentation rho where
  toSubmodule :=
    { carrier := {v | ∃ s : Finset ℕ, ∀ n ∉ s, v n = 0}
      zero_mem' := ⟨∅, fun n _ => by rfl⟩
      add_mem' := by
        rintro v w ⟨s, hs⟩ ⟨t, ht⟩
        refine ⟨s ∪ t, fun n hn => ?_⟩
        change v n + w n = 0
        simp [hs n (fun h => hn (Finset.mem_union_left _ h)),
          ht n (fun h => hn (Finset.mem_union_right _ h))]
      smul_mem' := by
        rintro a v ⟨s, hs⟩
        exact ⟨s, fun n hn => by change a * v n = 0; rw [hs n hn, mul_zero]⟩ }
  apply_mem_toSubmodule g := by
    rintro v ⟨s, hs⟩
    exact ⟨s, fun n hn => by rw [rho_val, hs n hn, mul_zero]⟩

lemma single_mem (i : ℕ) (a : ℝ) : lp.single 1 i a ∈ D :=
  ⟨{i}, fun n hn => lp.single_apply_ne _ _ _ (by simpa using hn)⟩

def flip (n : ℕ) : G := fun i => if i = n then Multiplicative.ofAdd (1 : ZMod 2) else 1

lemma flip_ch (n : ℕ) : ch (flip n n) = -1 := by
  have h : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Sign) := by decide
  simp [flip, ch, h]

lemma flip_out (n i : ℕ) (h : i ≠ n) : flip n i = 1 := by simp [flip, h]

lemma open_support (S : Set G) (ho : IsOpen S) (h1 : (1 : G) ∈ S) :
    ∃ s : Finset ℕ, ∀ n ∉ s, flip n ∈ S := by
  obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.mp ho 1 h1
  refine ⟨s, fun n hn => hsub ?_⟩
  intro i hi
  rw [flip_out n i (fun e => hn (e ▸ hi))]
  exact (hu i hi).2

noncomputable def vInf : V :=
  ⟨fun n => (1/2 : ℝ)^n, by
    apply memℓp_gen
    simpa using (summable_geometric_of_norm_lt_one (show ‖(1/2 : ℝ)‖ < 1 by norm_num)).norm⟩

lemma vInf_ne (n : ℕ) : vInf n ≠ 0 := by change (1/2 : ℝ)^n ≠ 0; positivity

lemma outside (s : Finset ℕ) : ∃ n, n ∉ s := by
  refine ⟨s.sup id + 1, fun h => ?_⟩
  have hh := Finset.le_sup (f := id) h
  exact Nat.not_succ_le_self _ hh

lemma vInf_not : vInf ∉ D := by
  rintro ⟨s, hs⟩
  obtain ⟨n, hn⟩ := outside s
  exact vInf_ne n (hs n hn)

end OMA.P_mo_157983

open OMA.P_mo_157983

theorem OMA.solution : type_of% @OMA.S_mo_157983.main := by
  classical
  refine ⟨inferInstance, inferInstance, inferInstance, rho, D, ?_, ?_, ?_, ?_, ?_, ?_, ?_, single_mem, ?_, ?_⟩
  · intro g
    apply AddMonoidHomClass.isometry_of_norm
    intro v
    simp only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal), rho_val, norm_mul, ch_norm, one_mul]
  · intro v
    apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (1 : ENNReal) ≠ ⊤) v)
    exact Filter.Eventually.of_forall fun s => D.toSubmodule.sum_mem fun i _ => single_mem i (v i)
  · rintro v ⟨s, hs⟩
    apply isOpen_pi_iff.mpr
    intro g hg
    refine ⟨s, fun i => {g i}, fun i _ => ⟨isOpen_discrete _, by simp⟩, ?_⟩
    intro h hh
    apply lp.ext; funext n
    change ch (h n) * v n = v n
    by_cases hn : n ∈ s
    · have he : h n = g n := hh n hn
      rw [he]
      exact congrArg (fun w : V => w n) hg
    · simp [hs n hn]
  · intro H ho
    obtain ⟨s, hs⟩ := open_support H ho H.one_mem
    refine ⟨s, fun v hv n hn => ?_⟩
    have he := congrArg (fun w : V => w n) (hv (flip n) (hs n hn))
    change ch (flip n n) * v n = v n at he
    rw [flip_ch] at he
    linarith
  · intro h
    letI := h
    obtain ⟨C, hc⟩ := exists_isCompl D
    have hbot : D ⊓ C = ⊥ := hc.inf_eq_bot
    have htop : D ⊔ C = ⊤ := hc.sup_eq_top
    have hz : ∀ v ∈ C, v = 0 := by
      intro v hv
      apply lp.ext; funext n
      have hd : v - rho (flip n) v ∈ D := by
        refine ⟨{n}, fun i hi => ?_⟩
        change v i - ch (flip n i) * v i = 0
        rw [flip_out n i (by simpa using hi), ch_one, one_mul, sub_self]
      have hC : v - rho (flip n) v ∈ C := C.toSubmodule.sub_mem hv (C.apply_mem_toSubmodule _ hv)
      have hmem : v - rho (flip n) v ∈ D ⊓ C := ⟨hd, hC⟩
      rw [hbot] at hmem
      have he : v - rho (flip n) v = 0 := hmem
      have he' := congrArg (fun w : V => w n) he
      change v n - ch (flip n n) * v n = 0 at he'
      rw [flip_ch] at he'
      change v n = 0
      linarith
    have ht : vInf ∈ D ⊔ C := by rw [htop]; trivial
    change vInf ∈ D.toSubmodule ⊔ C.toSubmodule at ht
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp ht
    rw [hz y hy, add_zero] at he
    exact vInf_not (he ▸ hx)
  · refine ⟨vInf, fun ho => ?_⟩
    obtain ⟨s, hs⟩ := open_support _ ho (by change rho 1 vInf = vInf; simp)
    obtain ⟨n, hn⟩ := outside s
    have he := congrArg (fun w : V => w n) (hs n hn)
    change ch (flip n n) * vInf n = vInf n at he
    rw [flip_ch] at he
    exact vInf_ne n (by linarith)
  · rintro v ⟨s, hs⟩
    refine ⟨s, ?_⟩
    apply lp.ext; funext n
    simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
    split_ifs with h
    · rfl
    · exact hs n h
  · intro g i
    refine ⟨ch (g i), fun b => ?_⟩
    apply lp.ext; funext n
    change ch (g n) * (lp.single 1 i b : V) n = (lp.single 1 i (ch (g i) * b) : V) n
    by_cases hn : n = i
    · subst n; simp [lp.single_apply_self]
    · simp [Pi.single_eq_of_ne hn]
  · intro s a h i hi
    have he := congrArg (fun w : V => w i) h
    change ((∑ j ∈ s, lp.single 1 j (a j) : V) : ℕ → ℝ) i = ((0 : V) : ℕ → ℝ) i at he
    simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single, if_pos hi, lp.coeFn_zero, Pi.zero_apply] at he
    exact he
