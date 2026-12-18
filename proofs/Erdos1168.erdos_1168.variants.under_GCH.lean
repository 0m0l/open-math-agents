import FormalConjectures.ErdosProblems.«1168»
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole

namespace P1168
open Cardinal Ordinal Set
open scoped Cardinal

noncomputable section

private lemma ule {α ι : Type} {κ μ : Cardinal} (A : ι → Set α) (hι : #ι ≤ κ) (hA : ∀ i, #(A i) ≤ μ) :
    #(⋃ i, A i) ≤ κ * μ :=
  (mk_iUnion_le A).trans (mul_le_mul' hι (ciSup_le' hA))

private lemma ules {α ι : Type} {μ : Cardinal} (hμ : ℵ₀ ≤ μ) (A : ι → Set α) (hι : #ι ≤ μ) (hA : ∀ i, #(A i) ≤ μ) :
    #(⋃ i, A i) ≤ μ :=
  (ule A hι hA).trans_eq (mul_eq_self hμ)

private def step {α : Type} (f : α → Set α) (S : Set α) : Set α := S ∪ ⋃ x ∈ S, f x
private def cl {α : Type} (f : α → Set α) (S : Set α) : Set α := ⋃ n : ℕ, (step f)^[n] S

private lemma cl_cl {α : Type} (f : α → Set α) (S : Set α) : ∀ x ∈ cl f S, f x ⊆ cl f S := fun x hx y hy => by
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨n + 1, by rw [Function.iterate_succ_apply']; exact Or.inr (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨hn, hy⟩⟩)⟩

private lemma cl_card {α : Type} {μ : Cardinal} (hμ : ℵ₀ ≤ μ) (f : α → Set α) (hf : ∀ x, #(f x) ≤ μ)
    (S : Set α) (hS : #S ≤ μ) : #(cl f S) ≤ μ :=
  ules hμ _ (by simpa using hμ) fun n => by
    induction n with
    | zero => exact hS
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (mk_union_le _ _).trans ((add_le_add ih ?_).trans_eq (by rw [add_eq_max hμ, max_self]))
      rw [biUnion_eq_iUnion]
      exact ules hμ _ ih fun x => hf x.1

private lemma out {α : Type} {μ : Cardinal} (R S : Set α) (hS : #S ≤ μ) (hR : μ < #R) : (R \ S).Nonempty := by
  by_contra h
  exact hR.not_ge ((mk_le_mk_of_subset fun x hx => by by_contra hx'; exact h ⟨x, hx, hx'⟩).trans hS)

private lemma greedy {α : Type} [LinearOrder α] [WellFoundedLT α] {μ : Cardinal}
    (N : α → Set α) (hN : ∀ x, #(N x) ≤ μ) :
    ∃ c : α → (Order.succ μ).ord.ToType, ∀ x y, y < x → y ∈ N x → c x ≠ c y := by
  classical
  let C := (Order.succ μ).ord.ToType
  let F (x : α) (p : ∀ y, y < x → C) : Set C := range fun y : {y // y < x ∧ y ∈ N x} => p y.1 y.2.1
  have hF (x p) : #(F x p) ≤ μ := mk_range_le.trans ((mk_le_mk_of_subset fun _ h => h.2).trans (hN x))
  have hG : μ < #(univ : Set C) := by simp [C]
  let s x p := (out univ (F x p) (hF x p) hG).choose
  let c := wellFounded_lt.fix s
  refine ⟨c, fun x y hlt hy he => ?_⟩
  rw [show c x = s x fun y _ => c y from WellFounded.fix_eq _ _ _] at he
  exact (out univ (F x fun y _ => c y) (hF x fun y _ => c y) hG).choose_spec.2 ⟨⟨y, hlt, hy⟩, he.symm⟩

private lemma transv {α ι : Type} {μ : Cardinal} (hμ : ℵ₀ ≤ μ) (hι : #ι ≤ μ) (f : α → Set α)
    (hf : ∀ x, #(f x) ≤ μ) (A : ι → Set α) (hA : ∀ i, Order.succ μ < #(A i)) :
    ∃ B : Set α, #B ≤ μ ∧ (∀ i, (B ∩ A i).Nonempty) ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → y ∉ f x := by
  classical
  let X := (Order.succ (Order.succ μ)).ord.ToType
  let Sm := {S : Set α // #S ≤ μ ∧ ∀ x ∈ S, f x ⊆ S}
  let old (i : X) (p : ∀ j, j < i → Sm) : Set α := ⋃ j : Iio i, (p j.1 j.2).1
  have hOld (i p) : #(old i p) ≤ Order.succ μ := by
    have hi : #(Iio i) ≤ Order.succ μ := Order.le_of_lt_succ (by simpa [X] using mk_Iio_lt i (by simp [X]))
    exact (ule _ hi fun j => (p j.1 j.2).2.1).trans
      ((mul_le_mul' le_rfl (Order.le_succ μ)).trans_eq (mul_eq_self (hμ.trans (Order.le_succ μ))))
  let pt i p k := (out (A k) (old i p) (hOld i p) (hA k)).choose
  have hpt i p k : pt i p k ∈ A k \ old i p := (out (A k) (old i p) (hOld i p) (hA k)).choose_spec
  let bld i p : Sm := ⟨cl f (range (pt i p)), cl_card hμ f hf _ (mk_range_le.trans hι), cl_cl f _⟩
  let seq : X → Sm := wellFounded_lt.fix bld
  have hseq i : seq i = bld i fun j _ => seq j := WellFounded.fix_eq _ _ _
  let L (i : X) := (seq i).1 \ old i fun j _ => seq j
  have hInc {i j : X} (hij : i < j) : (seq i).1 ⊆ old j fun k _ => seq k := fun x hx => mem_iUnion.2 ⟨⟨i, hij⟩, hx⟩
  have hDis {i j : X} (hij : i ≠ j) : Disjoint (L i) (L j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint_left.2 fun x hi hj => hj.2 (hInc h hi.1)
    · exact (disjoint_left.2 fun x hi hj => hj.2 (hInc h hi.1)).symm
  have hMeet j i : (L j ∩ A i).Nonempty := by
    let p : ∀ k, k < j → Sm := fun k _ => seq k
    exact ⟨pt j p i, ⟨by rw [hseq]; exact mem_iUnion.2 ⟨0, mem_range_self i⟩, (hpt j p i).2⟩, (hpt j p i).1⟩
  let S (i : X) := ⋃ x ∈ L i, f x
  have hS i : #(S i) ≤ μ := by
    rw [show S i = ⋃ x : L i, f x.1 from biUnion_eq_iUnion _ _]
    exact ules hμ _ ((mk_le_mk_of_subset sdiff_subset).trans (seq i).2.1) fun x => hf x.1
  let N (i : X) : Set X := {j | (L j ∩ S i).Nonempty}
  have hN i : #(N i) ≤ μ := by
    let w (j : N i) : S i := ⟨j.2.choose, j.2.choose_spec.2⟩
    refine (mk_le_of_injective (f := w) fun j k he => Subtype.ext ?_).trans (hS i)
    by_contra hn
    have h2 := k.2.choose_spec.1
    have he' : j.2.choose = k.2.choose := congrArg Subtype.val he
    rw [← he'] at h2
    exact disjoint_left.1 (hDis hn) j.2.choose_spec.1 h2
  obtain ⟨c, hc⟩ := greedy N hN
  obtain ⟨q, hq⟩ := infinite_pigeonhole_card_lt c (by simp [X])
    (by simpa [X] using hμ.trans ((Order.le_succ μ).trans (Order.le_succ _)))
  let e : ι ↪ c ⁻¹' {q} := Classical.choice ((le_def _ _).1 (hι.trans ((Order.le_succ μ).trans (by simpa using hq.le))))
  let z i := (hMeet (e i).1 i).choose
  have hz i : z i ∈ L (e i).1 ∧ z i ∈ A i := (hMeet (e i).1 i).choose_spec
  refine ⟨range z, mk_range_le.trans hι, fun i => ⟨z i, mem_range_self i, (hz i).2⟩, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hn h
  have hij : (e i).1 ≠ (e j).1 := fun he => hn (congrArg z (e.injective (Subtype.ext he)))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hz j).1.2 (hInc hlt ((seq (e i).1).2.2 _ (hz i).1.1 h))
  · exact hc _ _ hgt ⟨z j, (hz j).1, mem_iUnion.2 ⟨z i, mem_iUnion.2 ⟨(hz i).1, h⟩⟩⟩ ((e i).2.trans (e j).2.symm)

abbrev κ : Cardinal.{0} := ℵ_ ω
abbrev τ : Cardinal.{0} := Order.succ κ
private abbrev V := τ.ord.ToType
private abbrev Req := {S : Set V // #S = κ}
private def μ (n : ℕ) : Cardinal.{0} := ℵ_ (n : Ordinal)

private lemma hV : #V = τ := by rw [mk_toType, card_ord]

private lemma neg (hGCH : GCH) : ¬ CardinalCountableColorRamsey τ := by
  classical
  have hκ : ℵ₀ ≤ κ := aleph0_le_aleph _
  have hIdx : Nonempty (Req ↪ V) := by
    let e (S : Req) : κ.out ≃ S.1 := (Cardinal.eq.mp (by rw [mk_out, S.2])).some
    let f (S : Req) (x : κ.out) : V := (e S x).1
    have hr (S : Req) : range (f S) = S.1 := by
      ext x; constructor
      · rintro ⟨a, rfl⟩; exact (e S a).2
      · intro hx; obtain ⟨a, ha⟩ := (e S).surjective ⟨x, hx⟩; exact ⟨a, congrArg Subtype.val ha⟩
    have hpow : (2 : Cardinal.{0}) ^ κ = τ := by
      change (2 : Cardinal.{0}) ^ ℵ_ (ω : Ordinal.{0}) = Order.succ (ℵ_ (ω : Ordinal.{0}))
      rw [succ_aleph, ← Order.succ_eq_add_one]; exact hGCH ω
    have hfc : #(κ.out → V) = τ := by
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_out, hV, ← hpow, ← power_mul, mul_eq_self hκ]
    exact (le_def _ _).mp ((mk_le_of_injective (f := f) fun S T h => Subtype.ext (by rw [← hr S, ← hr T, h])).trans_eq (hfc.trans hV.symm))
  obtain ⟨idx⟩ := hIdx
  let El (b : V) := {S : Req // idx S < b ∧ S.1 ⊆ Iio b}
  have hEl (b : V) : #(El b) ≤ κ := by
    have hi : #(El b) ≤ #(Iio b) := mk_le_of_injective (f := fun S : El b => (⟨idx S.1, S.2.1⟩ : Iio b))
      fun S T h => Subtype.ext (idx.injective (congrArg Subtype.val h))
    have hb : #(Iio b) < τ := by have h := mk_Iio_lt b (by rw [hV, type_toType]); rwa [hV] at h
    exact hi.trans (Order.lt_succ_iff.mp hb)
  let enum (b : V) : El b ↪ κ.ord.ToType := ((le_def _ _).mp (by rw [mk_toType, card_ord]; exact hEl b)).some
  let I (b : V) (n : ℕ) := {S : El b // ((enum b S).toOrd : Ordinal) < (μ n).ord}
  have hI (b : V) (n : ℕ) : #(I b n) ≤ μ n := by
    let f (i : I b n) : (μ n).ord.ToType := ToType.mk ⟨(enum b i.1).toOrd, i.2⟩
    have hi : Function.Injective f := fun S T h => Subtype.ext ((enum b).injective
      (ToType.mk.symm.injective (Subtype.ext (congrArg (fun t : Iio (μ n).ord => (t : Ordinal))
        ((ToType.mk (o := (μ n).ord)).injective h)))))
    simpa only [mk_toType, card_ord] using mk_le_of_injective hi
  let A (b : V) (n : ℕ) (S : I b n) : Set V := S.1.1.1
  let Row (b : V) := (n : ℕ) → {B : Set V // #B ≤ μ n ∧ B ⊆ Iio b}
  let pred (b : V) (p : ∀ x, x < b → Row x) (n : ℕ) (x : V) : Set V := if h : x < b then (p x h n).1 else ∅
  have hp (b p n x) : #(pred b p n x) ≤ μ n := by dsimp [pred]; split; exact (p x ‹_› n).2.1; simp
  have hμlt (n : ℕ) : Order.succ (μ n) < κ := by
    rw [μ, succ_aleph, aleph_lt_aleph, ← Nat.cast_add_one]; exact natCast_lt_omega0 _
  let hStep b p n := transv (aleph0_le_aleph _) (hI b n) (pred b p n) (hp b p n) (A b n) fun S => S.1.1.2 ▸ hμlt n
  let F (b : V) (p : ∀ x, x < b → Row x) : Row b := fun n =>
    ⟨(hStep b p n).choose ∩ Iio b, (mk_le_mk_of_subset inter_subset_left).trans (hStep b p n).choose_spec.1, inter_subset_right⟩
  let rows : (b : V) → Row b := wellFounded_lt.fix F
  have hFix b : rows b = F b fun x _ => rows x := WellFounded.fix_eq wellFounded_lt F b
  let R (b : V) (n : ℕ) : Set V := (rows b n).1
  have hhit b n i : (R b n ∩ A b n i).Nonempty := by
    change ((rows b n).1 ∩ A b n i).Nonempty
    rw [hFix]
    obtain ⟨x, hx, hxi⟩ := (hStep b (fun x _ => rows x) n).choose_spec.2.1 i
    exact ⟨x, ⟨hx, i.1.2.2 hxi⟩, hxi⟩
  have hfree b n x (hx : x ∈ R b n) y (hy : y ∈ R b n) (hxy : x ≠ y) : y ∉ R x n := by
    change x ∈ (rows b n).1 at hx; change y ∈ (rows b n).1 at hy
    rw [hFix] at hx hy
    have h := (hStep b (fun x _ => rows x) n).choose_spec.2.2 x hx.1 y hy.1 hxy
    have hxb : x < b := hx.2
    simpa [pred, hxb, R] using h
  let ev (x y : V) : ℕ := if h : ∃ n, x ∈ R y n then Nat.find h + 1 else 0
  let col : Sym2 V → ℕ := Sym2.lift ⟨fun x y => ev (min x y) (max x y), fun x y => by simp [min_comm, max_comm]⟩
  have hmem {x y : V} {n : ℕ} (hxy : x < y) (h : col s(x, y) = n + 1) : x ∈ R y n := by
    change ev (min x y) (max x y) = n + 1 at h
    rw [min_eq_left hxy.le, max_eq_right hxy.le] at h
    dsimp [ev] at h; split at h
    · exact (show Nat.find _ = n by omega) ▸ Nat.find_spec ‹_›
    · omega
  have hns {x y z : V} {n : ℕ} (hxy : x < y) (hyz : y < z)
      (h1 : col s(x, y) = n + 1) (h2 : col s(x, z) = n + 1) (h3 : col s(y, z) = n + 1) : False :=
    hfree z n y (hmem hyz h3) x (hmem (hxy.trans hyz) h2) hxy.ne' (hmem hxy h1)
  intro hRam
  obtain ⟨X, hX, hCard⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h1, h2, h3⟩ := hRam col
  · obtain ⟨e⟩ := (le_def κ.out X).mp (by rw [mk_out, hCard]; exact (Order.lt_succ _).le)
    let f (x : κ.out) : V := (e x).1
    let S : Req := ⟨range f, (mk_range_eq f fun x y he => e.injective (Subtype.ext he)).trans (mk_out _)⟩
    have hSub : S.1 ⊆ X := by rintro _ ⟨a, rfl⟩; exact (e a).2
    have hsup : (⨆ j : S.1, (j.1.toOrd : Ordinal)) < τ.ord :=
      iSup_lt_of_lt_cof (by rw [(isRegular_succ hκ).cof_ord, S.2]; exact Order.lt_succ _) fun j => j.1.toOrd.2
    let z : V := ToType.mk ⟨⨆ j : S.1, (j.1.toOrd : Ordinal), hsup⟩
    have hz (x : V) (hx : x ∈ S.1) : x ≤ z := by
      apply ToType.mk.symm.le_iff_le.mp; dsimp [z]; rw [OrderIso.symm_apply_apply]
      exact le_ciSup (f := fun j : S.1 => (j.1.toOrd : Ordinal)) ⟨τ.ord, by rintro _ ⟨j, rfl⟩; exact (Set.mem_Iio.mp j.1.toOrd.2).le⟩ ⟨x, hx⟩
    let t := max (idx S) z
    have ht : #(Iic t) < τ := by
      have h := mk_Iic_lt t (by rw [hV, type_toType]) (by rw [hV]; exact hκ.trans (Order.lt_succ _).le)
      rwa [hV] at h
    have ⟨b, hb, htb⟩ : ∃ b ∈ X, t < b := by
      by_contra! hn
      exact not_le_of_gt ht (hCard.symm.trans_le (mk_le_mk_of_subset fun b hb => hn b hb))
    let S' : El b := ⟨S, (le_max_left _ _).trans_lt htb, fun x hx => ((hz x hx).trans (le_max_right _ _)).trans_lt htb⟩
    obtain ⟨o, ho⟩ := exists_lt_of_lt_ciSup' ((lt_ord.mp (Set.mem_Iio.mp (enum b S').toOrd.2)).trans_le (aleph_limit isSuccLimit_omega0).le)
    obtain ⟨n, hn⟩ := lt_omega0.mp o.2
    let i : I b n := ⟨S', lt_ord.mpr (by simpa only [μ, ← hn] using ho)⟩
    obtain ⟨x, hx, hxi⟩ := hhit b n i
    have hxb : x < b := (rows b n).2.2 hx
    have hpos : 0 < col s(x, b) := by
      change 0 < ev (min x b) (max x b)
      rw [min_eq_left hxb.le, max_eq_right hxb.le]; simp [ev, (⟨n, hx⟩ : ∃ m, x ∈ R b m)]
    exact Nat.ne_of_gt hpos (hX x (hSub hxi) b hb hxb.ne)
  · wlog hxy' : x < y generalizing x y
    · exact this y x hxy.symm hyz hxz (by rwa [Sym2.eq_swap]) h3 h2 (lt_of_le_of_ne (not_lt.mp hxy') hxy.symm)
    rcases lt_or_gt_of_ne hyz with hyz' | hzy'
    · exact hns hxy' hyz' h1 h2 h3
    · rcases lt_or_gt_of_ne hxz with hxz' | hzx'
      · exact hns hxz' hzy' h2 h1 (by rwa [Sym2.eq_swap])
      · exact hns hzx' hxy' (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) h1

universe u
private lemma neg_lift {c : Cardinal.{0}} (h : ¬ CardinalCountableColorRamsey c) :
    ¬ CardinalCountableColorRamsey (lift.{u} c) := by
  let C := lift.{u} c
  let e : C.ord.ToType ≃ c.ord.ToType := (lift_mk_eq'.mp (by simp only [mk_ord_toType, Cardinal.lift_uzero, C])).some
  intro hL; apply h; intro col
  rcases hL (col ∘ Sym2.map e) with ⟨X, hX, hC⟩ | ⟨n, x, y, z, hxy, hxz, hyz, h1, h2, h3⟩
  · refine Or.inl ⟨e '' X, ?_, lift_injective (by simpa only [hC, Cardinal.lift_uzero, C] using mk_image_eq_lift e X e.injective)⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hn; exact hX x hx y hy fun hxy => hn (congrArg e hxy)
  · exact Or.inr ⟨n, e x, e y, e z, fun he => hxy (e.injective he), fun he => hxz (e.injective he), fun he => hyz (e.injective he), h1, h2, h3⟩

end
end P1168

theorem OMA.solution : type_of% @Erdos1168.erdos_1168.variants.under_GCH := fun hGCH => by
  rw [← Cardinal.succ_aleph]
  simpa only [P1168.τ, P1168.κ, Cardinal.lift_succ, Cardinal.lift_aleph, Ordinal.lift_omega0] using
    P1168.neg_lift (P1168.neg hGCH)
