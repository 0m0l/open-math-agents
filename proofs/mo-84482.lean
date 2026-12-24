import OMAStatements.S_mo_84482
import Mathlib

open OMA.S_mo_84482
namespace OMA.P_mo_84482

lemma bettiZero (ds : List Nat) : 1 ≤ extBetti ds 0 := by
  induction ds with
  | nil => simp [extBetti]
  | cons d ds ih => simp only [extBetti]; omega

lemma bettiMem (ds : List Nat) (d : Nat) (hd : d ∈ ds) : 1 ≤ extBetti ds d := by
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [extBetti, le_refl, ↓reduceIte, Nat.sub_self]; have := bettiZero ds; omega
    · have := ih hd; simp only [extBetti]; omega

lemma rankOne (n : Nat) (ds : List Nat) (hn : 1 ≤ n)
    (odd : ∀ d ∈ ds, d % 2 = 1) (h : ∀ k, extBetti ds k = sphereBetti n k) :
    n % 2 = 1 ∧ ds.length = 1 ∧ ds = [n] := by
  have allN : ∀ d ∈ ds, d = n := by
    intro d hd
    have hp := bettiMem ds d hd
    have ho := odd d hd
    rw [h, sphereBetti, if_neg (by omega : d ≠ 0), zero_add] at hp
    by_contra he
    simp [he] at hp
  cases ds with
  | nil => have hh := h n; simp [extBetti, sphereBetti] at hh
  | cons d ds =>
    have hd := allN d (by simp)
    subst d
    refine ⟨odd n (by simp), ?_⟩
    cases ds with
    | nil => simp
    | cons e es =>
      have he := allN e (by simp)
      have hp := bettiMem (e :: es) n (by simp [he])
      have hz := bettiZero (e :: es)
      have hh := h n
      rw [extBetti, if_pos (le_refl n), Nat.sub_self, sphereBetti,
        if_neg (by omega : n ≠ 0), if_pos rfl, zero_add] at hh
      omega

lemma rootsPair (rs : List Rat) (h : IsReducedRootSystem1D rs) :
    rs.length = 0 ∨ rs.length = 2 := by
  rcases h with ⟨nd, nz, neg, crystall, red⟩
  cases rs with
  | nil => exact Or.inl rfl
  | cons a rs =>
    have ha : a ∈ a :: rs := by simp
    have hn := nz a ha
    have hmemb : ∀ b ∈ a :: rs, b ∈ [a, -a] := by
      intro b hb
      obtain ⟨m, hm⟩ := crystall a ha b hb
      obtain ⟨k, hk⟩ := crystall b hb a ha
      have hp : (4 - (m : Rat) * (k : Rat)) * a = 0 := by
        linear_combination 2 * hk + (k : Rat) * hm
      have hmk : m * k = 4 := by
        have : (m : Rat) * (k : Rat) = 4 := by
          have := (mul_eq_zero.mp hp).resolve_right hn
          linarith
        exact_mod_cast this
      have hbnd : m.natAbs ≤ 4 :=
        Int.natAbs_le_of_dvd_ne_zero ⟨k, hmk.symm⟩ (by decide)
      have a2 := red a ha
      have na2 := red (-a) (neg a ha)
      have b2 := red b hb
      have nb2 := red (-b) (neg b hb)
      have hmlo : -4 ≤ m := by omega
      have hmhi : m ≤ 4 := by omega
      interval_cases m <;> norm_num at hm hmk
      all_goals first
        | omega
        | (exfalso; apply a2; convert hb using 1 <;> linarith)
        | (exfalso; apply na2; convert hb using 1 <;> linarith)
        | (exfalso; apply b2; convert ha using 1 <;> linarith)
        | (exfalso; apply nb2; convert ha using 1 <;> linarith)
        | (simp only [List.mem_cons, List.not_mem_nil, or_false]; first | (left; linarith) | (right; linarith))
    have nd' : [a, -a].Nodup := by simp [show a ≠ -a by intro e; apply hn; linarith]
    have hsub : [a, -a] ⊆ a :: rs := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ha
      · exact neg a ha
    have hle := (nd.subperm hmemb).length_le
    have hge := (nd'.subperm hsub).length_le
    exact Or.inr (Nat.le_antisymm hle hge)

lemma qEq {u v : Quat} (a : u.a = v.a) (b : u.b = v.b) (c : u.c = v.c)
    (d : u.d = v.d) : u = v := by cases u; cases v; simp_all [Quat.mk.injEq]
lemma assocQ (u v w : Quat) : qMul (qMul u v) w = qMul u (qMul v w) := by
  apply qEq <;> simp only [qMul] <;> ring
lemma oneQ (u : Quat) : qMul qOne u = u ∧ qMul u qOne = u := by
  constructor <;> apply qEq <;> simp [qMul, qOne]
lemma invQ (u : Quat) (hu : onS3 u) : qMul u (qConj u) = qOne ∧ qMul (qConj u) u = qOne := by
  dsimp [onS3, qNormSq] at hu
  constructor <;> apply qEq <;> simp only [qMul, qConj, qOne] <;> first | (solve | ring) | linear_combination hu
lemma conjQ (u : Quat) : qNormSq (qConj u) = qNormSq u := by simp only [qNormSq, qConj]; ring
lemma normQ (u v : Quat) : qNormSq (qMul u v) = qNormSq u * qNormSq v := by
  simp only [qNormSq, qMul]; ring
lemma unitMul (u v : Quat) (hu : onS3 u) (hv : onS3 v) : onS3 (qMul u v) := by
  unfold onS3 at *; rw [normQ, hu, hv, mul_one]
lemma unitConj (u : Quat) (hu : onS3 u) : onS3 (qConj u) := by unfold onS3 at *; rwa [conjQ]
lemma unitAd (u t : Quat) (hu : onS3 u) (ht : onS3 t) : onS3 (qAd u t) :=
  unitMul _ _ (unitMul _ _ hu ht) (unitConj _ hu)
lemma adMul (u v t : Quat) : qAd (qMul u v) t = qAd u (qAd v t) := by
  have hc : qConj (qMul u v) = qMul (qConj v) (qConj u) := by
    apply qEq <;> simp only [qMul, qConj] <;> ring
  simp only [qAd, hc, assocQ]
lemma adOne (t : Quat) : qAd qOne t = t := by
  simp [qAd, show qConj qOne = qOne by apply qEq <;> norm_num [qOne, qConj], (oneQ t).1, (oneQ t).2]
lemma commI (u : Quat) : qMul u qI = qMul qI u ↔ u.c = 0 ∧ u.d = 0 := by
  constructor
  · intro h
    have hc := congrArg Quat.c h
    have hd := congrArg Quat.d h
    norm_num [qMul, qI] at hc hd
    constructor <;> linarith
  · rintro ⟨hc, hd⟩
    apply qEq <;> simp [qMul, qI, hc, hd]
lemma adIff (u : Quat) (hu : onS3 u) : qAd u qI = qI ↔ inMaxTorus u := by
  have h : qMul (qAd u qI) u = qMul u qI := by
    simp only [qAd, assocQ, (invQ u hu).2, (oneQ qI).2]
  constructor
  · intro e
    exact ⟨hu, (commI u).mp (h.symm.trans (congrArg (fun t => qMul t u) e))⟩
  · intro ht
    rw [qAd, (commI u).mpr ht.2, assocQ, (invQ u hu).1, (oneQ qI).2]

lemma adCoords (u t : Quat) (hu : onS3 u) (hc : t.c = 0) (hd : t.d = 0) :
    qAd u t = ⟨t.a, t.b * (qAd u qI).b, t.b * (qAd u qI).c, t.b * (qAd u qI).d⟩ := by
  dsimp [onS3, qNormSq] at hu
  apply qEq <;> simp only [qAd, qMul, qConj, qI, hc, hd] <;>
    first | (solve | ring) | linear_combination t.a * hu
lemma scalarI (u : Quat) (hu : onS3 u) : (qAd u qI).a = 0 := by
  simpa [qI] using congrArg Quat.a (adCoords u qI hu rfl rfl)
lemma onI : onS3 qI := by norm_num [onS3, qNormSq, qI]
lemma torusI : inMaxTorus qI := ⟨onI, rfl, rfl⟩
lemma fiber (u v : Quat) (hu : onS3 u) (hv : onS3 v) :
    hopfMap u = hopfMap v ↔ inMaxTorus (qMul (qConj u) v) := by
  rw [← adIff _ (unitMul _ _ (unitConj _ hu) hv), adMul]
  have hc : qAd (qConj u) (qAd u qI) = qI := by
    rw [← adMul, (invQ u hu).2, adOne]
  constructor
  · intro h
    have e : qAd u qI = qAd v qI := by
      apply qEq ((scalarI u hu).trans (scalarI v hv).symm)
      · exact congrArg Prod.fst h
      · exact congrArg (fun p => p.2.1) h
      · exact congrArg (fun p => p.2.2) h
    rwa [← e]
  · intro h
    have e := congrArg (qAd u) h
    rw [← adMul, (invQ u hu).1, adOne] at e
    exact congrArg (fun q : Quat => (q.b, q.c, q.d)) e.symm

lemma normal (u : Quat) (hu : onS3 u) :
    ((∀ t, inMaxTorus t → inMaxTorus (qAd u t)) ↔
      inMaxTorus u ∨ inMaxTorus (qMul (qConj qJ) u)) := by
  have p : (qAd u qI).c = 2 * (u.a * u.d + u.b * u.c) := by simp only [qAd, qMul, qConj, qI]; ring
  have q : (qAd u qI).d = 2 * (u.b * u.d - u.a * u.c) := by simp only [qAd, qMul, qConj, qI]; ring
  have uj : onS3 (qMul (qConj qJ) u) := unitMul _ _ (unitConj _ (by norm_num [onS3, qNormSq, qJ])) hu
  have hj : inMaxTorus (qMul (qConj qJ) u) ↔ u.a = 0 ∧ u.b = 0 := by
    unfold inMaxTorus
    rw [and_iff_right uj]
    simp [qMul, qConj, qJ]
  rw [hj]
  constructor
  · intro h
    obtain ⟨_, hc, hd⟩ := h qI torusI
    rw [p] at hc
    rw [q] at hd
    have hz : (u.a ^ 2 + u.b ^ 2) * (u.c ^ 2 + u.d ^ 2) = 0 := by
      linear_combination (u.a * u.d + u.b * u.c) / 2 * hc + (u.b * u.d - u.a * u.c) / 2 * hd
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inr ⟨by nlinarith [sq_nonneg u.b], by nlinarith [sq_nonneg u.a]⟩
    · exact Or.inl ⟨hu, by nlinarith [sq_nonneg u.d], by nlinarith [sq_nonneg u.c]⟩
  · intro h t ht
    have hz : (qAd u qI).c = 0 ∧ (qAd u qI).d = 0 := by
      rcases h with ⟨_, h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [p, q, h₁, h₂]
    exact ⟨unitAd u t hu ht.1, by rw [adCoords u t hu ht.2.1 ht.2.2]; simp [hz.1],
      by rw [adCoords u t hu ht.2.1 ht.2.2]; simp [hz.2]⟩

lemma imageTor (u v : Quat) (hu : onS3 u) (hv : onS3 v)
    (h : hopfMap u = hopfMap v ∨ hopfMap u = s2Neg (hopfMap v))
    (x : Quat) (hx : ∃ t, inMaxTorus t ∧ x = qAd u t) :
    ∃ t, inMaxTorus t ∧ x = qAd v t := by
  obtain ⟨t, ht, rfl⟩ := hx
  rcases h with hp | hp
  · refine ⟨t, ht, ?_⟩
    rw [adCoords u t hu ht.2.1 ht.2.2, adCoords v t hv ht.2.1 ht.2.2]
    exact congrArg (fun p : Rat × Rat × Rat => Quat.mk t.a (t.b * p.1) (t.b * p.2.1) (t.b * p.2.2)) hp
  · let s : Quat := ⟨t.a, -t.b, 0, 0⟩
    have hs : inMaxTorus s := by
      obtain ⟨ht, hc, hd⟩ := ht
      exact ⟨by simpa [s, onS3, qNormSq, hc, hd] using ht, rfl, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [adCoords u t hu ht.2.1 ht.2.2, adCoords v s hv rfl rfl]
    simpa [s, hopfMap, s2Neg, mul_neg, neg_mul] using
      congrArg (fun p : Rat × Rat × Rat => Quat.mk t.a (t.b * p.1) (t.b * p.2.1) (t.b * p.2.2)) hp

lemma torEquiv (u v : Quat) (hu : onS3 u) (hv : onS3 v) :
    (∀ x, (∃ t, inMaxTorus t ∧ x = qAd u t) ↔ (∃ t, inMaxTorus t ∧ x = qAd v t)) ↔
      hopfMap u = hopfMap v ∨ hopfMap u = s2Neg (hopfMap v) := by
  constructor
  · intro h
    obtain ⟨t, ht, he⟩ := (h (qAd u qI)).mp ⟨qI, torusI, rfl⟩
    rw [adCoords v t hv ht.2.1 ht.2.2] at he
    have ha : t.a = 0 := (congrArg Quat.a he).symm.trans (scalarI u hu)
    have hn := ht.1
    simp [onS3, qNormSq, ha, ht.2.1, ht.2.2] at hn
    rcases mul_eq_zero.mp (show (t.b - 1) * (t.b + 1) = 0 by nlinarith) with hb | hb
    · left
      have hb' : t.b = 1 := by linarith
      simpa [hopfMap, hb'] using congrArg (fun z : Quat => (z.b, z.c, z.d)) he
    · right
      have hb' : t.b = -1 := by linarith
      simpa [hopfMap, s2Neg, hb', neg_mul] using congrArg (fun z : Quat => (z.b, z.c, z.d)) he
  · intro h x
    have h' : hopfMap v = hopfMap u ∨ hopfMap v = s2Neg (hopfMap u) := by
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by simpa [s2Neg] using (congrArg s2Neg h).symm)
    exact ⟨imageTor u v hu hv h x, imageTor v u hv hu h' x⟩

end OMA.P_mo_84482

open OMA.P_mo_84482
theorem OMA.solution : type_of% @OMA.S_mo_84482.main := by
  refine ⟨rankOne, rootsPair, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [IsReducedRootSystem1D]
  · norm_num [IsReducedRootSystem1D]
    repeat first | apply And.intro | (refine ⟨2, ?_⟩; decide) | (refine ⟨-2, ?_⟩; decide)
  · intro n ds rs hn ho hb hr he
    rcases rootsPair rs hr with h | h <;> rw [(rankOne n ds hn ho hb).2.1, h] at he
    · exact Or.inl he
    · exact Or.inr he
  · refine ⟨by norm_num [onS1, cOne], ?_, ?_, ?_, ?_, ?_, ?_, ⟨(0, 1), by norm_num [onS1, cOne]⟩⟩
    · intro x y hx hy
      unfold onS1 at *
      have hm : (cMul x y).1 * (cMul x y).1 + (cMul x y).2 * (cMul x y).2 =
          (x.1 * x.1 + x.2 * x.2) * (y.1 * y.1 + y.2 * y.2) := by simp only [cMul]; ring
      rw [hm, hx, hy, mul_one]
    · intro x hx; simpa [onS1, cConj] using hx
    · intros; apply Prod.ext <;> simp only [cMul] <;> ring
    · intro x; constructor <;> apply Prod.ext <;> simp [cOne, cMul]
    · intro x hx
      unfold onS1 at hx
      constructor <;> apply Prod.ext <;> simp only [cMul, cConj, cOne] <;> first | (solve | ring) | linear_combination hx
    · intros; apply Prod.ext <;> simp only [cMul] <;> ring
  · exact ⟨by norm_num [onS3, qNormSq, qOne], onI, by norm_num [onS3, qNormSq, qJ],
      unitMul, unitConj, assocQ, oneQ, invQ, by intro h; norm_num [qMul, qI, qJ] at h⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro p; simp [onS1, inMaxTorus, embedS1, onS3, qNormSq]
    · intros; apply qEq <;> simp [embedS1, cMul, qMul]
    · intro q ⟨hq, hc, hd⟩
      exact ⟨(q.a, q.b), by simpa [onS1, onS3, qNormSq, hc, hd] using hq,
        qEq rfl rfl hc.symm hd.symm⟩
    · intro q hq
      constructor
      · intro h; exact ⟨hq, (commI q).mp (h qI torusI)⟩
      · rintro ⟨_, hc, hd⟩ t ⟨_, tc, td⟩
        apply qEq <;> simp [qMul, hc, hd, tc, td] <;> ring
  · refine ⟨?_, fiber⟩
    intro u hu
    simpa [onS2, hopfMap, onS3, qNormSq, scalarI u hu] using unitAd u qI hu onI
  · refine ⟨normal, ?_, torEquiv⟩
    rintro u ⟨⟨hu, hc, hd⟩, _, h₁, h₂⟩
    norm_num [qMul, qConj, qJ] at h₁ h₂
    norm_num [onS3, qNormSq, hc, hd, h₁, h₂] at hu
