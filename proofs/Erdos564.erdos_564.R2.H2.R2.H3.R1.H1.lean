import OMAReductions.R_Erdos564_erdos_564_R2_H2_R2_H3_R1
import Mathlib

/-! A finite extraction bound for four-colour triple forcing. -/
namespace FourTriple

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/Erdos564.erdos_564.R2.H2.R2.lean#L22-L193 (via LTS Wiki)
private lemma fin4_fiber_pigeonhole {α : Type*} [DecidableEq α]
    (S : Finset α) (M : ℕ) (hM : 1 ≤ M) (hcard : 4 * M ≤ S.card) (φ : α → Fin 4) :
    ∃ c : Fin 4, M ≤ (S.filter (fun x : α => φ x = c)).card := by
  by_contra! hlt
  have h0 : (S.filter (fun x : α => φ x = 0)).card ≤ M - 1 := by
    have := hlt 0; omega
  have h1 : (S.filter (fun x : α => φ x = 1)).card ≤ M - 1 := by
    have := hlt 1; omega
  have h2 : (S.filter (fun x : α => φ x = 2)).card ≤ M - 1 := by
    have := hlt 2; omega
  have h3 : (S.filter (fun x : α => φ x = 3)).card ≤ M - 1 := by
    have := hlt 3; omega
  have hsum : S.card = ∑ c : Fin 4, (S.filter (fun x : α => φ x = c)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := φ) (s := S) (t := (Finset.univ : Finset (Fin 4)))
      (fun x _ => Finset.mem_univ (φ x)))
  rw [Fin.sum_univ_four] at hsum
  omega

private lemma iter_fin4_pigeonhole {m : ℕ}
    (B R : Finset (Fin m)) (M : ℕ) (hM : 1 ≤ M)
    (hcard : 4 ^ B.card * M ≤ R.card)
    (f : Finset (Fin m) → Fin 4) (v : Fin m) :
    ∃ R' : Finset (Fin m), R' ⊆ R ∧ M ≤ R'.card ∧
      ∀ x ∈ B, ∃ c : Fin 4, ∀ z ∈ R', f {x, v, z} = c := by
  induction B using Finset.induction generalizing M with
  | empty =>
    refine ⟨R, Finset.Subset.refl R, by simpa using hcard, ?_⟩
    intro x hx
    exact False.elim (Finset.notMem_empty x hx)
  | @insert a B ha ih =>
    have h4M : 1 ≤ 4 * M := by omega
    have hcard_step : 4 ^ B.card * (4 * M) ≤ R.card := by
      rw [Finset.card_insert_of_notMem ha, pow_succ] at hcard
      linarith
    obtain ⟨R₁, hR₁sub, hR₁card, hR₁const⟩ := ih (4 * M) h4M hcard_step
    obtain ⟨c₀, hc₀⟩ := fin4_fiber_pigeonhole R₁ M hM hR₁card (fun z : Fin m => f {a, v, z})
    refine ⟨R₁.filter (fun z : Fin m => f {a, v, z} = c₀),
      (Finset.filter_subset _ _).trans hR₁sub, hc₀, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxB
    · refine ⟨c₀, fun z hz => (Finset.mem_filter.mp hz).2⟩
    · obtain ⟨cx, hcx⟩ := hR₁const x hxB
      exact ⟨cx, fun z hz => hcx z (Finset.mem_filter.mp hz).1⟩

private lemma erdos_rado_step_loop {m r : ℕ} (f : Finset (Fin m) → Fin 4) :
    ∀ t : ℕ, t ≤ r →
      ∀ (A R : Finset (Fin m)),
        A.card = t →
        (∀ a ∈ A, ∀ z ∈ R, a < z) →
        (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A ∪ R, ∀ z' ∈ A ∪ R,
          x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'}) →
        5 ^ ((r - t) + r.choose 2 - t.choose 2) ≤ R.card →
        ∃ U : Finset (Fin m), U.card = r ∧
          ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
            x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'} := by
  intro t htr
  obtain ⟨k, hkt⟩ : ∃ k : ℕ, k = r - t := ⟨r - t, rfl⟩
  induction k generalizing t with
  | zero =>
    intro A R hAcard _ hAcanon _
    have htr_eq : t = r := by omega
    refine ⟨A, hAcard.trans htr_eq, ?_⟩
    intro x hx y hy z hz z' hz' hxy hyz hyz'
    exact hAcanon x hx y hy z (Finset.mem_union_left R hz) z'
      (Finset.mem_union_left R hz') hxy hyz hyz'
  | succ k ih =>
    intro A R hAcard hltAR hAcanon hRcard
    have htlt : t < r := by omega
    have htc_le : t.choose 2 + t ≤ r.choose 2 := by
      have hsucc : (t + 1).choose 2 ≤ r.choose 2 := Nat.choose_le_choose 2 htlt
      rwa [Nat.choose_succ_succ, Nat.choose_one_right, add_comm t] at hsucc
    have hexp_eq :
        (r - t) + r.choose 2 - t.choose 2 =
          1 + t + ((r - (t + 1)) + r.choose 2 - (t + 1).choose 2) := by
      have hsucc : (t + 1).choose 2 = t.choose 2 + t := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      omega
    have hexp_pos : 1 ≤ (r - t) + r.choose 2 - t.choose 2 := by omega
    have hRpos : 5 ≤ R.card := by
      calc 5 = 5 ^ 1 := (pow_one 5).symm
        _ ≤ 5 ^ ((r - t) + r.choose 2 - t.choose 2) := Nat.pow_le_pow_right (by decide) hexp_pos
        _ ≤ R.card := hRcard
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    let v : Fin m := R.min' hRne
    have hvR : v ∈ R := R.min'_mem hRne
    have hvnotA : v ∉ A := fun hvA => (lt_irrefl v) (hltAR v hvA v hvR)
    let R₀ : Finset (Fin m) := R.erase v
    have hvlt_R₀ : ∀ z ∈ R₀, v < z := fun z hz =>
      lt_of_le_of_ne (R.min'_le z (Finset.mem_erase.mp hz).2) (Finset.mem_erase.mp hz).1.symm
    let E' : ℕ := (r - (t + 1)) + r.choose 2 - (t + 1).choose 2
    have hMpos : 1 ≤ 5 ^ E' := Nat.one_le_pow E' 5 (by decide)
    have hR₀_card : 4 ^ A.card * 5 ^ E' ≤ R₀.card := by
      have h45 : 4 ^ t ≤ 5 ^ t := Nat.pow_le_pow_left (by decide) t
      have hmul1 : 4 ^ t * 5 ^ E' ≤ 5 ^ t * 5 ^ E' := Nat.mul_le_mul_right _ h45
      have hpow_split : 5 ^ ((r - t) + r.choose 2 - t.choose 2) = 5 * (5 ^ t * 5 ^ E') := by
        rw [hexp_eq, pow_add, pow_add, pow_one, mul_assoc]
      have hR₀_eq : R₀.card + 1 = R.card := Finset.card_erase_add_one hvR
      rw [hAcard]
      have : 5 * (5 ^ t * 5 ^ E') ≤ R₀.card + 1 := by linarith [hRcard, hpow_split]
      have : 1 ≤ 5 ^ t * 5 ^ E' := Nat.mul_pos (Nat.one_le_pow t 5 (by decide)) hMpos
      omega
    obtain ⟨R₁, hR₁sub, hR₁card, hR₁const⟩ :=
      iter_fin4_pigeonhole A R₀ (5 ^ E') hMpos hR₀_card f v
    let A' : Finset (Fin m) := insert v A
    have hA'card : A'.card = t + 1 := by
      rw [Finset.card_insert_of_notMem hvnotA, hAcard]
    have hltA'R₁ : ∀ a ∈ A', ∀ z ∈ R₁, a < z := by
      intro a ha z hz
      have hz₀ : z ∈ R₀ := hR₁sub hz
      rcases Finset.mem_insert.mp ha with rfl | haA
      · exact hvlt_R₀ z hz₀
      · exact hltAR a haA z (Finset.mem_erase.mp hz₀).2
    have hsub_union : A' ∪ R₁ ⊆ A ∪ R := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwA' | hwR₁
      · rcases Finset.mem_insert.mp hwA' with rfl | hwA
        · exact Finset.mem_union_right A hvR
        · exact Finset.mem_union_left R hwA
      · exact Finset.mem_union_right A (Finset.mem_erase.mp (hR₁sub hwR₁)).2
    have hA'canon : ∀ x ∈ A', ∀ y ∈ A', ∀ z ∈ A' ∪ R₁, ∀ z' ∈ A' ∪ R₁,
        x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'} := by
      intro x hx y hy z hz z' hz' hxy hyz hyz'
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exfalso
        rcases Finset.mem_insert.mp hy with rfl | hyA
        · exact lt_irrefl v hxy
        · exact lt_asymm hxy (hltAR y hyA v hvR)
      · rcases Finset.mem_insert.mp hy with rfl | hyA
        · have hzR₁ : z ∈ R₁ := by
            rcases Finset.mem_union.mp hz with hzA' | hzR₁
            · exfalso
              rcases Finset.mem_insert.mp hzA' with rfl | hzA
              · exact lt_irrefl v hyz
              · exact lt_asymm hyz (hltAR z hzA v hvR)
            · exact hzR₁
          have hz'R₁ : z' ∈ R₁ := by
            rcases Finset.mem_union.mp hz' with hz'A' | hz'R₁
            · exfalso
              rcases Finset.mem_insert.mp hz'A' with rfl | hz'A
              · exact lt_irrefl v hyz'
              · exact lt_asymm hyz' (hltAR z' hz'A v hvR)
            · exact hz'R₁
          obtain ⟨c, hc⟩ := hR₁const x hxA
          exact (hc z hzR₁).trans (hc z' hz'R₁).symm
        · exact hAcanon x hxA y hyA z (hsub_union hz) z' (hsub_union hz') hxy hyz hyz'
    exact ih (t + 1) (by omega) (by omega) A' R₁ hA'card hltA'R₁ hA'canon hR₁card

private theorem erdos_rado_left_canonical {m r : ℕ} (hm : 5 ^ (r ^ 2) ≤ m)
    (f : Finset (Fin m) → Fin 4) :
    ∃ U : Finset (Fin m), U.card = r ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
        x < y → y < z → y < z' → f {x, y, z} = f {x, y, z'} := by
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨∅, rfl, fun x hx => False.elim (Finset.notMem_empty x hx)⟩
  · have hexp_le : r + r.choose 2 ≤ r ^ 2 := by
      have h2 : 2 * r + 2 * r.choose 2 ≤ 2 * r ^ 2 := by
        have hch : 2 * r.choose 2 = r * (r - 1) := by
          rw [Nat.choose_two_right, mul_comm 2]
          exact Nat.div_mul_cancel (Nat.even_mul_pred_self r).two_dvd
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        zify [hr1] at hch ⊢
        nlinarith
      omega
    have hcard0 : 5 ^ ((r - 0) + r.choose 2 - (0 : ℕ).choose 2) ≤ (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      simpa using (Nat.pow_le_pow_right (by decide) hexp_le).trans hm
    exact erdos_rado_step_loop f 0 (Nat.zero_le r) ∅ Finset.univ rfl
      (fun a ha => False.elim (Finset.notMem_empty a ha))
      (fun x hx => False.elim (Finset.notMem_empty x hx))
      hcard0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/Erdos564.erdos_564.R2.H2.R2.lean#L671-L1047 (via LTS Wiki)
private lemma graph2_erdos_1947_seed (d t : ℕ) (hsize : 2 * d.choose t < 2 ^ t.choose 2) :
    ∃ c : ℕ → ℕ → Bool, ∀ S : Finset ℕ, S ⊆ Finset.range d → S.card = t →
      ∀ b : Bool, ¬ (∀ x ∈ S, ∀ y ∈ S, x < y → c x y = b) := by
  classical
  by_cases hsmall : d < t
  · refine ⟨fun _ _ => false, fun S hsub hcard _ _ => ?_⟩
    have := Finset.card_le_card hsub
    simp [hcard] at this
    omega
  · let V : Finset ℕ := Finset.range d
    let E : Finset (Finset ℕ) := V.powersetCard 2
    let F : Finset (Finset ℕ) := V.powersetCard t
    let inside : Finset ℕ → Finset (Finset ℕ) := fun S => S.powersetCard 2
    let free : Finset ℕ → Finset (Finset (Finset ℕ)) := fun S => (E \ inside S).powerset
    let bad : Finset ℕ → Finset (Finset (Finset ℕ)) :=
      fun S => free S ∪ (free S).image (fun G => G ∪ inside S)
    have hcap : ∀ S ∈ F, (bad S).card ≤ 2 * 2 ^ (E.card - t.choose 2) := by
      intro S hS
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      have hins : inside S ⊆ E := Finset.powersetCard_mono hsub
      have hfree : (free S).card = 2 ^ (E.card - t.choose 2) := by
        simp only [free, Finset.card_powerset, Finset.card_sdiff_of_subset hins,
          inside, Finset.card_powersetCard, hcard]
      have hun := Finset.card_union_le (free S) ((free S).image (fun G => G ∪ inside S))
      have him := @Finset.card_image_le _ _ (free S) (fun G => G ∪ inside S) _
      dsimp only [bad]
      omega
    have hall := Finset.card_biUnion_le_card_mul F bad _ hcap
    have htE : t.choose 2 ≤ E.card := by
      simpa [E, V] using Nat.choose_le_choose 2 (Nat.le_of_not_gt hsmall)
    have hcount : (F.biUnion bad).card < E.powerset.card := by
      apply lt_of_le_of_lt hall
      rw [Finset.card_powerset]
      have h := Nat.mul_lt_mul_of_pos_right hsize (show 0 < 2 ^ (E.card - t.choose 2) by positivity)
      rw [← pow_add, Nat.add_sub_of_le htE] at h
      simpa [F, V, mul_left_comm, mul_comm, mul_assoc] using h
    obtain ⟨G, hG, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcount
    refine ⟨fun x y => decide ({x, y} ∈ G), fun S hsub hcard b hmono => ?_⟩
    have hSF : S ∈ F := Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
    have hvals : ∀ e ∈ inside S, decide (e ∈ G) = b := by
      intro e he
      obtain ⟨es, ec⟩ := Finset.mem_powersetCard.mp he
      obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.mp ec
      have hx := es (Finset.mem_insert_self x {y})
      have hy := es (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rcases lt_or_gt_of_ne hne with h | h
      · exact hmono x hx y hy h
      · simpa [Finset.pair_comm] using hmono y hy x hx h
    apply hgood
    apply Finset.mem_biUnion.mpr
    refine ⟨S, hSF, ?_⟩
    cases b with
    | false =>
      apply Finset.mem_union_left
      apply Finset.mem_powerset.mpr
      intro e he
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp hG) he,
        fun hi => (of_decide_eq_false (hvals e hi)) he⟩
    | true =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      have hinc : inside S ⊆ G := fun e hi => of_decide_eq_true (hvals e hi)
      exact ⟨G \ inside S,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff_left (inside S) (Finset.mem_powerset.mp hG)),
        Finset.sdiff_union_of_subset hinc⟩

private lemma delta_split_props {d x y : ℕ} (hxy : x < y) (hy : y < 2 ^ d) :
    let u := (Finset.range d).sup (fun i : ℕ => if x / 2 ^ i = y / 2 ^ i then 0 else i)
    u < d ∧ x / 2 ^ u < y / 2 ^ u ∧ x / 2 ^ (u + 1) = y / 2 ^ (u + 1) ∧
      (x / 2 ^ u) % 2 = 0 ∧ (y / 2 ^ u) % 2 = 1 := by
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    simp at hy
    omega
  intro u
  have hu_lt : u < d := by
    by_cases hu0 : u = 0
    · omega
    · have hne : (Finset.range d).Nonempty := ⟨0, Finset.mem_range.mpr hd_pos⟩
      obtain ⟨i, hi, hisup⟩ := Finset.exists_mem_eq_sup (Finset.range d) hne
        (fun i : ℕ => if x / 2 ^ i = y / 2 ^ i then 0 else i)
      change u = _ at hisup
      split_ifs at hisup with hdiv
      · omega
      · subst hisup
        exact Finset.mem_range.mp hi
  have hdiv_ne : x / 2 ^ u ≠ y / 2 ^ u := by
    by_cases hu0 : u = 0
    · rw [hu0]; simp [hxy.ne]
    · have hne : (Finset.range d).Nonempty := ⟨0, Finset.mem_range.mpr hd_pos⟩
      obtain ⟨i, _, hisup⟩ := Finset.exists_mem_eq_sup (Finset.range d) hne
        (fun i : ℕ => if x / 2 ^ i = y / 2 ^ i then 0 else i)
      change u = _ at hisup
      split_ifs at hisup with hdiv
      · omega
      · rw [hisup]; exact hdiv
  have hdiv_lt : x / 2 ^ u < y / 2 ^ u :=
    lt_of_le_of_ne (Nat.div_le_div_right hxy.le) hdiv_ne
  have hdiv_succ : x / 2 ^ (u + 1) = y / 2 ^ (u + 1) := by
    by_cases hlt : u + 1 < d
    · by_contra hne
      have hle : (if x / 2 ^ (u + 1) = y / 2 ^ (u + 1) then 0 else u + 1) ≤ u :=
        Finset.le_sup (f := fun i : ℕ => if x / 2 ^ i = y / 2 ^ i then 0 else i)
          (Finset.mem_range.mpr hlt)
      rw [if_neg hne] at hle
      omega
    · have heq : u + 1 = d := by omega
      rw [heq, Nat.div_eq_of_lt (hxy.trans hy), Nat.div_eq_of_lt hy]
  have hquot2 : (x / 2 ^ u) / 2 = (y / 2 ^ u) / 2 := by
    simpa [Nat.div_div_eq_div_mul, pow_succ] using hdiv_succ
  refine ⟨hu_lt, hdiv_lt, hdiv_succ, ?_, ?_⟩ <;> omega

private lemma delta_ultrametric {d x y z : ℕ} (hxy : x < y) (hyz : y < z) (hz : z < 2 ^ d) :
    let δ : ℕ → ℕ → ℕ := fun a b =>
      (Finset.range d).sup (fun i : ℕ => if a / 2 ^ i = b / 2 ^ i then 0 else i)
    δ x y ≠ δ y z ∧ δ x z = max (δ x y) (δ y z) := by
  intro δ
  have h1 := delta_split_props hxy (hyz.trans hz)
  have h2 := delta_split_props hyz hz
  have h3 := delta_split_props (hxy.trans hyz) hz
  change δ x y < d ∧ x / 2 ^ δ x y < y / 2 ^ δ x y ∧
    x / 2 ^ (δ x y + 1) = y / 2 ^ (δ x y + 1) ∧
    (x / 2 ^ δ x y) % 2 = 0 ∧ (y / 2 ^ δ x y) % 2 = 1 at h1
  change δ y z < d ∧ y / 2 ^ δ y z < z / 2 ^ δ y z ∧
    y / 2 ^ (δ y z + 1) = z / 2 ^ (δ y z + 1) ∧
    (y / 2 ^ δ y z) % 2 = 0 ∧ (z / 2 ^ δ y z) % 2 = 1 at h2
  change δ x z < d ∧ x / 2 ^ δ x z < z / 2 ^ δ x z ∧
    x / 2 ^ (δ x z + 1) = z / 2 ^ (δ x z + 1) ∧
    (x / 2 ^ δ x z) % 2 = 0 ∧ (z / 2 ^ δ x z) % 2 = 1 at h3
  rcases h1 with ⟨hu_lt, hxy_div, hxy_succ, _, hy_odd⟩
  rcases h2 with ⟨hv_lt, hyz_div, hyz_succ, hy_even, _⟩
  rcases h3 with ⟨hw_lt, hxz_div, hxz_succ, _, _⟩
  have hne : δ x y ≠ δ y z := by
    intro heq
    rw [heq] at hy_odd
    omega
  refine ⟨hne, ?_⟩
  let M : ℕ := max (δ x y) (δ y z)
  have hM_div_ne : x / 2 ^ M ≠ z / 2 ^ M := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hM_eq : M = δ y z := max_eq_right hlt.le
      have hxy_M : x / 2 ^ M = y / 2 ^ M := by
        obtain ⟨k, hk⟩ : ∃ k, M = (δ x y + 1) + k := ⟨M - (δ x y + 1), by omega⟩
        rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hxy_succ]
      rw [hxy_M, hM_eq]
      exact hyz_div.ne
    · have hM_eq : M = δ x y := max_eq_left hgt.le
      have hyz_M : y / 2 ^ M = z / 2 ^ M := by
        obtain ⟨k, hk⟩ : ∃ k, M = (δ y z + 1) + k := ⟨M - (δ y z + 1), by omega⟩
        rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hyz_succ]
      rw [← hyz_M, hM_eq]
      exact hxy_div.ne
  have hM_le : M ≤ δ x z := by
    have hM_lt : M < d := max_lt hu_lt hv_lt
    have hle := Finset.le_sup (f := fun i : ℕ => if x / 2 ^ i = z / 2 ^ i then 0 else i)
      (Finset.mem_range.mpr hM_lt)
    simpa [hM_div_ne] using hle
  have hxz_le : δ x z ≤ M := by
    by_contra! hgt
    have hxy_w : x / 2 ^ (δ x z) = y / 2 ^ (δ x z) := by
      have : δ x y + 1 ≤ δ x z := by
        have : δ x y ≤ M := le_max_left _ _; omega
      obtain ⟨k, hk⟩ : ∃ k, δ x z = (δ x y + 1) + k := ⟨δ x z - (δ x y + 1), by omega⟩
      rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hxy_succ]
    have hyz_w : y / 2 ^ (δ x z) = z / 2 ^ (δ x z) := by
      have : δ y z + 1 ≤ δ x z := by
        have : δ y z ≤ M := le_max_right _ _; omega
      obtain ⟨k, hk⟩ : ∃ k, δ x z = (δ y z + 1) + k := ⟨δ x z - (δ y z + 1), by omega⟩
      rw [hk, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hyz_succ]
    exact hxz_div.ne (hxy_w.trans hyz_w)
  omega

private theorem stepping_up_four_color_finite {k d m : ℕ} (hk : 1 ≤ k)
    (hsize : 2 * d.choose (k - 1) < 2 ^ (k - 1).choose 2)
    (hram : ∀ f : Finset (Fin m) → Fin 4,
      ∃ A : Finset (Fin m), A.card = k ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ A → e.card = 3 → f e = b) :
    2 ^ d < m := by
  classical
  by_contra! hm
  obtain ⟨c, hseed⟩ := graph2_erdos_1947_seed d (k - 1) hsize
  let δ : ℕ → ℕ → ℕ := fun a b =>
    (Finset.range d).sup (fun i : ℕ => if a / 2 ^ i = b / 2 ^ i then 0 else i)
  let pat : ℕ → ℕ → ℕ → Fin 4 := fun x y z =>
    let u := δ x y
    let v := δ y z
    ⟨(if u < v then 2 else 0) + (if c (min u v) (max u v) then 1 else 0), by
      split_ifs <;> omega⟩
  let paint : Finset (Fin m) → Fin 4 := fun e =>
    if h0 : ∃ a ∈ e, ∃ b ∈ e, ∃ w ∈ e, a < b ∧ b < w then
      let a := e.min' ⟨h0.choose, h0.choose_spec.1⟩
      let e1 := e.erase a
      if h1 : e1.Nonempty then
        let b := e1.min' h1
        let w := e.max' ⟨h0.choose, h0.choose_spec.1⟩
        pat a.val b.val w.val
      else 0
    else 0
  have hpaint_exact : ∀ u v w : Fin m, u < v → v < w →
      paint {u, v, w} = pat u.val v.val w.val := by
    intro u v w huv hvw
    have hex : ∃ a ∈ ({u, v, w} : Finset (Fin m)),
        ∃ b ∈ ({u, v, w} : Finset (Fin m)),
        ∃ z ∈ ({u, v, w} : Finset (Fin m)), a < b ∧ b < z :=
      ⟨u, by simp, v, by simp, w, by simp, huv, hvw⟩
    have hmin : ({u, v, w} : Finset (Fin m)).min' ⟨hex.choose, hex.choose_spec.1⟩ = u := by
      apply le_antisymm
      · exact Finset.min'_le _ u (by simp)
      · have ha := Finset.min'_mem ({u, v, w} : Finset (Fin m)) ⟨hex.choose, hex.choose_spec.1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with h | h | h <;> omega
    have hmax : ({u, v, w} : Finset (Fin m)).max' ⟨hex.choose, hex.choose_spec.1⟩ = w := by
      apply le_antisymm
      · have hmem := Finset.max'_mem ({u, v, w} : Finset (Fin m)) ⟨hex.choose, hex.choose_spec.1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> omega
      · exact Finset.le_max' _ w (by simp)
    have herase : ({u, v, w} : Finset (Fin m)).erase u = {v, w} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨huv.ne.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨(huv.trans hvw).ne.symm, Or.inr (Or.inr rfl)⟩
    have he1_ne : (({u, v, w} : Finset (Fin m)).erase u).Nonempty := by
      rw [herase]; simp
    have hmin2 : (({u, v, w} : Finset (Fin m)).erase u).min' he1_ne = v := by
      have hvw_min : ({v, w} : Finset (Fin m)).min' (by simp) = v := by
        apply le_antisymm (Finset.min'_le _ v (by simp))
        have hmem := Finset.min'_mem ({v, w} : Finset (Fin m)) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> omega
      simpa [herase] using hvw_min
    dsimp only [paint]
    rw [dif_pos hex]
    simp only [hmin, hmax]
    rw [dif_pos he1_ne, hmin2]
  obtain ⟨A, hAcard, b, hbmono⟩ := hram paint
  let S : Finset ℕ := A.image Fin.val
  have hScard : S.card = k := (Finset.card_image_of_injective A Fin.val_injective).trans hAcard
  have hSbound : ∀ x ∈ S, x < 2 ^ d := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact lt_of_lt_of_le u.isLt hm
  have hShom : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → pat x y z = b := by
    intro x hx y hy z hz hxy hyz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have huv : u < v := hxy
    have hvw : v < w := hyz
    have hsub : ({u, v, w} : Finset (Fin m)) ⊆ A := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u, v, w} : Finset (Fin m)).card = 3 := by
      have h1 : u ≠ v := huv.ne
      have h2 : v ≠ w := hvw.ne
      have h3 : u ≠ w := (huv.trans hvw).ne
      simp [h1, h2, h3]
    exact (hpaint_exact u v w huv hvw).symm.trans (hbmono {u, v, w} hsub hcard3)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let colBit : Bool := decide (b.val % 2 = 1)
  by_cases hdir : 2 ≤ b.val
  · let a0 : ℕ := S.min' hSne
    have ha0S : a0 ∈ S := S.min'_mem hSne
    let S' : Finset ℕ := S.erase a0
    have hlt_a0 : ∀ x ∈ S', a0 < x := fun x hx =>
      lt_of_le_of_ne (S.min'_le x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1.symm
    let fproj : ℕ → ℕ := fun x => δ a0 x
    have hpair : ∀ x ∈ S', ∀ y ∈ S', x < y →
        fproj x < fproj y ∧ c (fproj x) (fproj y) = colBit := by
      intro x hx y hy hxy
      have hult := delta_ultrametric (hlt_a0 x hx) hxy (hSbound y (Finset.mem_erase.mp hy).2)
      change δ a0 x ≠ δ x y ∧ δ a0 y = max (δ a0 x) (δ x y) at hult
      have hp := hShom a0 ha0S x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2
        (hlt_a0 x hx) hxy
      have hpval : (if δ a0 x < δ x y then 2 else 0) +
          (if c (min (δ a0 x) (δ x y)) (max (δ a0 x) (δ x y)) then 1 else 0) = b.val :=
        congrArg Fin.val hp
      have hlt_uv : δ a0 x < δ x y := by
        by_contra hnot
        rw [if_neg hnot] at hpval
        split_ifs at hpval <;> omega
      have hmax_eq : δ a0 y = δ x y := hult.2.trans (max_eq_right hlt_uv.le)
      have hcol_eq : c (δ a0 x) (δ x y) = colBit := by
        have hb_lt4 : b.val < 4 := b.isLt
        rw [if_pos hlt_uv, min_eq_left hlt_uv.le, max_eq_right hlt_uv.le] at hpval
        dsimp [colBit]
        cases hcval : c (δ a0 x) (δ x y) <;> rw [hcval] at hpval <;> simp at hpval ⊢ <;> omega
      dsimp [fproj]
      rw [hmax_eq]
      exact ⟨hlt_uv, hcol_eq⟩
    have hinj : Set.InjOn fproj (S' : Set ℕ) := by
      intro x hx y hy heq
      rcases lt_trichotomy x y with h | rfl | h
      · exact False.elim ((hpair x hx y hy h).1.ne heq)
      · rfl
      · exact False.elim ((hpair y hy x hx h).1.ne heq.symm)
    let T : Finset ℕ := S'.image fproj
    have hTsub : T ⊆ Finset.range d := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_range.mpr
        (delta_split_props (hlt_a0 x hx) (hSbound x (Finset.mem_erase.mp hx).2)).1
    have hTcard : T.card = k - 1 := by
      calc T.card = S'.card := Finset.card_image_of_injOn hinj
        _ = S.card - 1 := Finset.card_erase_of_mem ha0S
        _ = k - 1 := by rw [hScard]
    apply hseed T hTsub hTcard colBit
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rcases lt_trichotomy x y with h | rfl | h
    · exact (hpair x hx y hy h).2
    · exact False.elim (lt_irrefl _ huv)
    · exact False.elim (lt_asymm huv (hpair y hy x hx h).1)
  · let a0 : ℕ := S.max' hSne
    have ha0S : a0 ∈ S := S.max'_mem hSne
    let S' : Finset ℕ := S.erase a0
    have hgt_a0 : ∀ x ∈ S', x < a0 := fun x hx =>
      lt_of_le_of_ne (S.le_max' x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
    let fproj : ℕ → ℕ := fun x => δ x a0
    have hpair : ∀ x ∈ S', ∀ y ∈ S', x < y →
        fproj y < fproj x ∧ c (fproj y) (fproj x) = colBit := by
      intro x hx y hy hxy
      have hult := delta_ultrametric hxy (hgt_a0 y hy) (hSbound a0 ha0S)
      change δ x y ≠ δ y a0 ∧ δ x a0 = max (δ x y) (δ y a0) at hult
      have hp := hShom x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 a0 ha0S
        hxy (hgt_a0 y hy)
      have hpval : (if δ x y < δ y a0 then 2 else 0) +
          (if c (min (δ x y) (δ y a0)) (max (δ x y) (δ y a0)) then 1 else 0) = b.val :=
        congrArg Fin.val hp
      have hnot_lt : ¬ δ x y < δ y a0 := by
        intro hlt
        rw [if_pos hlt] at hpval
        split_ifs at hpval <;> omega
      have hgt_uv : δ y a0 < δ x y := lt_of_le_of_ne (Nat.le_of_not_lt hnot_lt) hult.1.symm
      have hmax_eq : δ x a0 = δ x y := hult.2.trans (max_eq_left hgt_uv.le)
      have hcol_eq : c (δ y a0) (δ x y) = colBit := by
        have hb_lt4 : b.val < 4 := b.isLt
        rw [if_neg hnot_lt, min_eq_right hgt_uv.le, max_eq_left hgt_uv.le] at hpval
        dsimp [colBit]
        cases hcval : c (δ y a0) (δ x y) <;> rw [hcval] at hpval <;> simp at hpval ⊢ <;> omega
      dsimp [fproj]
      rw [hmax_eq]
      exact ⟨hgt_uv, hcol_eq⟩
    have hinj : Set.InjOn fproj (S' : Set ℕ) := by
      intro x hx y hy heq
      rcases lt_trichotomy x y with h | rfl | h
      · exact False.elim ((hpair x hx y hy h).1.ne heq.symm)
      · rfl
      · exact False.elim ((hpair y hy x hx h).1.ne heq)
    let T : Finset ℕ := S'.image fproj
    have hTsub : T ⊆ Finset.range d := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_range.mpr
        (delta_split_props (hgt_a0 x hx) (hSbound a0 ha0S)).1
    have hTcard : T.card = k - 1 := by
      calc T.card = S'.card := Finset.card_image_of_injOn hinj
        _ = S.card - 1 := Finset.card_erase_of_mem ha0S
        _ = k - 1 := by rw [hScard]
    apply hseed T hTsub hTcard colBit
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rcases lt_trichotomy x y with h | rfl | h
    · exact False.elim (lt_asymm huv (hpair x hx y hy h).1)
    · exact False.elim (lt_irrefl _ huv)
    · exact (hpair y hy x hx h).2


theorem extract : ∀ m r s q : ℕ, 4*q+7 ≤ r → 4*q+7 ≤ s →
    (∀ f : Finset (Fin m) → Fin 4,
      ∃ S : Finset (Fin m), ∃ b : Fin 4,
        S.card = (if b.val < 2 then r else s) ∧
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) →
    ∀ f : Finset (Fin m) → Fin 4, ∃ U : Finset (Fin m), U.card = 2^q ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ z' ∈ U,
        x < y → y < z → y < z' → f {x,y,z} = f {x,y,z'} := by
  intro m r s q hr hs hforce f
  let k := 4*q+7
  let t := 4*q+6
  let d := 2^(2*q+2)
  have hc : ∀ g : Finset (Fin m) → Fin 4,
      ∃ A : Finset (Fin m), A.card = k ∧
        ∃ b : Fin 4, ∀ e : Finset (Fin m), e ⊆ A → e.card = 3 → g e = b := by
    intro g
    obtain ⟨S,b,hS,hb⟩ := hforce g
    have hh : k ≤ S.card := by rw [hS];split <;> assumption
    obtain ⟨A,hA,hk⟩ := Finset.exists_subset_card_eq hh
    exact ⟨A,hk,b,fun e he => hb e (he.trans hA)⟩
  have he : 1 + (2*q+2)*t < t.choose 2 := by
    rw [Nat.choose_two_right]
    have ht : t-1 = 4*q+5 := by unfold t;omega
    rw [ht]
    have : 2*(1+(2*q+2)*t+1) ≤ t*(4*q+5) := by unfold t;nlinarith
    omega
  have hsize : 2*d.choose t < 2 ^ t.choose 2 := by
    calc
      _ ≤ 2*d^t := Nat.mul_le_mul_left 2 (Nat.choose_le_pow d t)
      _ = 2^(1+(2*q+2)*t) := by unfold d; rw [pow_add 2 1,pow_one,pow_mul 2 (2*q+2) t]
      _ < _ := Nat.pow_lt_pow_right (by decide) he
  have hm := stepping_up_four_color_finite (k := k) (d := d) (by unfold k;omega)
    (by simpa only [show k-1 = t by unfold k t;omega] using hsize) hc
  apply erdos_rado_left_canonical _ f
  calc
    _ ≤ 8^((2^q)^2) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(3*((2^q)^2)) := (pow_mul 2 3 _).symm
    _ ≤ 2^d := by
      apply Nat.pow_le_pow_right (by decide)
      unfold d
      rw [pow_add,mul_comm 2 q,pow_mul]
      omega
    _ ≤ m := hm.le

end FourTriple

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R2_H2_R2_H3_R1.H1 := FourTriple.extract
