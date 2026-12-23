import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R2

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1

private lemma forall₂_snoc {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons h ih
private lemma link (closes : List (ℕ × ℕ × Bool) → ℕ → ℕ → ℕ → Prop)
    (hcl : closes = fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False)
    (h1153 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1153,1,false)] 1155 2 (10^21))
    (h1163 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1163,1,false)] 1165 2 (10^21))
    (h1171 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1171,1,false)] 1173 2 (10^21))
    (h1181 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1181,1,false)] 1183 2 (10^21))
    (h1187 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1187,1,false)] 1189 2 (10^21))
    (h1193 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1193,1,false)] 1195 2 (10^21))
    (h1201 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1201,1,false)] 1203 2 (10^21))
    (h1213 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1213,1,false)] 1215 2 (10^21))
    (h1217 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1217,1,false)] 1219 2 (10^21))
    (h1223 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1223,1,false)] 1225 2 (10^21))
    (h1229 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1229,1,false)] 1231 2 (10^21))
    (h1231 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1231,1,false)] 1233 2 (10^21))
    (h1237 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1237,1,false)] 1239 2 (10^21))
    (h1249 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1249,1,false)] 1251 2 (10^21))
    (h1259 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1259,1,false)] 1261 2 (10^21))
    (h1277 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1277,1,false)] 1279 2 (10^21))
    (h1279 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1279,1,false)] 1281 2 (10^21))
    (h1283 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1283,1,false)] 1285 2 (10^21))
    (h1289 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1289,1,false)] 1291 2 (10^21))
    (hrest3 : closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false)] 1291 3 (10^21)) :
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false)] 1153 3 (10^21) := by
  subst hcl
  intro xs ys ⟨hxs, hys, hlen⟩ hpp
  rcases ys with _ | ⟨⟨q, a⟩, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  simp only [List.foldr] at hys
  obtain ⟨hq, hq2, hqp, hqodd, ha, hrest⟩ := hys
  by_cases hbig : 1291 ≤ q
  · exact hrest3 xs [(q, a), y2, y3] ⟨hxs, ⟨hbig, hq2, hqp, hqodd, ha, hrest⟩, rfl⟩ hpp
  have hq3 : q = 1153 ∨ q = 1163 ∨ q = 1171 ∨ q = 1181 ∨ q = 1187 ∨ q = 1193 ∨ q = 1201 ∨ q = 1213 ∨ q = 1217 ∨ q = 1223 ∨ q = 1229 ∨ q = 1231 ∨ q = 1237 ∨ q = 1249 ∨ q = 1259 ∨ q = 1277 ∨ q = 1279 ∨ q = 1283 ∨ q = 1289 := by
    obtain ⟨k, rfl⟩ := hqodd
    have hk1 : 576 ≤ k := by omega
    have hk2 : k ≤ 644 := by omega
    interval_cases k <;> first | (norm_num at hqp; done) | norm_num
  have hR : ∀ p : ℕ, p = q → (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) (p, 1, false) (q, a) :=
    fun p hp => ⟨hqp, hp, ha, by intro h; cases h⟩
  have hpp' : (∀ x ∈ xs ++ [(q, a)] ++ [y2, y3], x.1.Prime) ∧
      (xs ++ [(q, a)] ++ [y2, y3]).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.append_assoc]; exact hpp
  rcases hq3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have key := h1153 (xs ++ [(1153, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1153 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1163 (xs ++ [(1163, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1163 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1171 (xs ++ [(1171, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1171 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1181 (xs ++ [(1181, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1181 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1187 (xs ++ [(1187, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1187 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1193 (xs ++ [(1193, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1193 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1201 (xs ++ [(1201, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1201 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1213 (xs ++ [(1213, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1213 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1217 (xs ++ [(1217, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1217 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1223 (xs ++ [(1223, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1223 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1229 (xs ++ [(1229, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1229 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1231 (xs ++ [(1231, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1231 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1237 (xs ++ [(1237, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1237 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1249 (xs ++ [(1249, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1249 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1259 (xs ++ [(1259, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1259 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1277 (xs ++ [(1277, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1277 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1279 (xs ++ [(1279, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1279 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1283 (xs ++ [(1283, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1283 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key
  · have key := h1289 (xs ++ [(1289, a)]) [y2, y3] ⟨forall₂_snoc hxs (hR 1289 rfl), hrest, rfl⟩ hpp'
    rw [List.append_assoc] at key
    exact key

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1153,1,false)] 1155 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1163,1,false)] 1165 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1171,1,false)] 1173 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1181,1,false)] 1183 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1187,1,false)] 1189 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1193,1,false)] 1195 2 (10^21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1201,1,false)] 1203 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1213,1,false)] 1215 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1217,1,false)] 1219 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1223,1,false)] 1225 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1229,1,false)] 1231 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1231,1,false)] 1233 2 (10^21)

def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1237,1,false)] 1239 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1249,1,false)] 1251 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1259,1,false)] 1261 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1277,1,false)] 1279 2 (10^21)

def H4 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1279,1,false)] 1281 2 (10^21) ∧
    closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1151,1,false),(1283,1,false)] 1285 2 (10^21)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4 ⟨b1289, hrest⟩
  obtain ⟨b1153, b1163, b1171, b1181, b1187, b1193⟩ := h1
  obtain ⟨b1201, b1213, b1217, b1223, b1229, b1231⟩ := h2
  obtain ⟨b1237, b1249, b1259, b1277⟩ := h3
  obtain ⟨b1279, b1283⟩ := h4
  have L := link _ rfl
  exact L b1153 b1163 b1171 b1181 b1187 b1193 b1201 b1213 b1217 b1223 b1229 b1231 b1237 b1249 b1259 b1277 b1279 b1283 b1289 hrest

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1
