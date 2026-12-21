import Target

namespace TriOrdinarization

def inResidueFamily (one two value : ℕ) : Prop :=
  value % 3 = 0 ∨
    (value % 3 = 1 ∧ 3 * one + 1 ≤ value) ∨
    (value % 3 = 2 ∧ 3 * two + 2 ≤ value)

theorem residue_family_closure {one two : ℕ} (boundOne : one ≤ 2 * two + 1)
    (boundTwo : two ≤ 2 * one) {a b : ℕ}
    (left : inResidueFamily one two a) (right : inResidueFamily one two b) :
    inResidueFamily one two (a + b) := by
  unfold inResidueFamily at *
  rw [Nat.add_mod]
  omega

def residueFamily (one two : ℕ) (boundOne : one ≤ 2 * two + 1) (boundTwo : two ≤ 2 * one) : AddSubmonoid ℕ where
  carrier := {value | inResidueFamily one two value}
  zero_mem' := Or.inl rfl
  add_mem' := residue_family_closure boundOne boundTwo

def swappedFamily (one two third : ℕ) (value : ℕ) : Prop :=
  value = third ∨ (inResidueFamily one two value ∧ value ≠ 3)

private theorem swap_closed_when_sums_above {one two third largest : ℕ}
    (first : 2 ≤ one) (second : 2 ≤ two)
    (boundOne : one ≤ 2 * two + 1) (boundTwo : two ≤ 2 * one)
    (above : ∀ n, largest < n → inResidueFamily one two n)
    (pairAbove : largest < third + third)
    (otherAbove : largest < third + 6) (thirdLarge : 3 < third) :
    ∀ a b, swappedFamily one two third a → swappedFamily one two third b →
      swappedFamily one two third (a + b) := by
  have tail (x : ℕ) (member : inResidueFamily one two x) (different : x ≠ 3) :
      x = 0 ∨ 6 ≤ x := by
    unfold inResidueFamily at member
    omega
  have addThird (x : ℕ) (member : inResidueFamily one two x) (different : x ≠ 3) :
      swappedFamily one two third (third + x) := by
    rcases tail x member different with rfl | large
    · exact Or.inl (Nat.add_zero _)
    · exact Or.inr ⟨above _ (by omega), by omega⟩
  intro a b ha hb
  rcases ha with rfl | ⟨ha, ha3⟩
  · rcases hb with rfl | ⟨hb, hb3⟩
    · exact Or.inr ⟨above _ pairAbove, by omega⟩
    · exact addThird _ hb hb3
  · rcases hb with rfl | ⟨hb, hb3⟩
    · simpa only [Nat.add_comm] using addThird _ ha ha3
    · refine Or.inr ⟨residue_family_closure boundOne boundTwo ha hb, ?_⟩
      rcases tail a ha ha3 with az | aLarge
      · simpa [az] using hb3
      · omega

theorem balanced_residues_swap {one two third : ℕ}
    (shapes : (one = two ∧ 3 ≤ one ∧ third = 3 * two - 4) ∨
      (one = two + 1 ∧ 2 ≤ two ∧ third = 3 * one - 5) ∨
      (one = two + 2 ∧ 3 ≤ two ∧ third = 3 * two - 1) ∨
      (two = one + 1 ∧ 3 ≤ one ∧ third = 3 * one - 2)) :
    ∀ a b, swappedFamily one two third a → swappedFamily one two third b →
      swappedFamily one two third (a + b) := by
  let largest := max (3 * one - 2) (3 * two - 1)
  apply swap_closed_when_sums_above (largest := largest)
  · omega
  · omega
  · omega
  · omega
  · intro n after
    unfold inResidueFamily
    have first := le_max_left (3 * one - 2) (3 * two - 1)
    have second := le_max_right (3 * one - 2) (3 * two - 1)
    change max (3 * one - 2) (3 * two - 1) < n at after
    omega
  · dsimp [largest]
    omega
  · dsimp [largest]
    omega
  · omega


def largestGap (one two : ℕ) : ℕ :=
  if two < one then 3 * one - 2 else 3 * two - 1

def secondGap (one two : ℕ) : ℕ :=
  if one = two then 3 * one - 2 else
  if one = two + 1 then 3 * two - 1 else
  if two < one then 3 * one - 5 else 3 * two - 4

def thirdGap (one two : ℕ) : ℕ :=
  if one = two then 3 * two - 4 else
  if one = two + 1 then 3 * one - 5 else
  if one = two + 2 then 3 * two - 1 else
  if two = one + 1 then 3 * one - 2 else
  if two < one then 3 * one - 8 else 3 * two - 7

theorem residue_family_three_largest_gaps {one two : ℕ}
    (posOne : 0 < one) (posTwo : 0 < two) (genus : 5 ≤ one + two) :
    thirdGap one two < secondGap one two ∧ secondGap one two < largestGap one two ∧
    ¬ inResidueFamily one two (largestGap one two) ∧
    ¬ inResidueFamily one two (secondGap one two) ∧
    ¬ inResidueFamily one two (thirdGap one two) ∧
    ∀ gap, thirdGap one two < gap → ¬ inResidueFamily one two gap →
      gap = largestGap one two ∨ gap = secondGap one two := by
  unfold largestGap secondGap thirdGap
  split_ifs <;> unfold inResidueFamily <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try intro gap after missing) <;> omega

private theorem swap_fails_at_gap {one two third gap : ℕ}
    (gapAbove : third < gap) (missing : ¬ inResidueFamily one two gap)
    (left right : ℕ) (sum : left + right = gap)
    (leftMem : swappedFamily one two third left) (rightMem : swappedFamily one two third right) :
    ¬ (∀ a b, swappedFamily one two third a → swappedFamily one two third b →
      swappedFamily one two third (a + b)) := by
  intro closed
  have impossible := closed left right leftMem rightMem
  rw [sum] at impossible
  exact impossible.elim (by omega) fun h => missing h.1

def balancedResidueCounts (one two : ℕ) : Prop :=
  (one = two ∧ 3 ≤ one) ∨ (one = two + 1 ∧ 2 ≤ two) ∨
    (one = two + 2 ∧ 3 ≤ two) ∨ (two = one + 1 ∧ 3 ≤ one)

theorem multiplicity_three_swap_iff {one two : ℕ}
    (posOne : 0 < one) (posTwo : 0 < two) (genus : 5 ≤ one + two) :
    (∀ a b, swappedFamily one two (thirdGap one two) a →
      swappedFamily one two (thirdGap one two) b →
      swappedFamily one two (thirdGap one two) (a + b)) ↔
    balancedResidueCounts one two := by
  unfold balancedResidueCounts
  have gaps := residue_family_three_largest_gaps posOne posTwo genus
  have gapAbove : thirdGap one two < largestGap one two := gaps.1.trans gaps.2.1
  have missing : ¬ inResidueFamily one two (largestGap one two) := gaps.2.2.1
  constructor
  · intro closed
    by_contra invalid
    by_cases close : one = two + 2 ∨ two = one + 1
    · have boundary : (one = 4 ∧ two = 2) ∨ (one = 2 ∧ two = 3) := by omega
      have sum : thirdGap one two + thirdGap one two = largestGap one two := by
        rcases boundary with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      exact swap_fails_at_gap gapAbove missing _ _ sum (Or.inl rfl) (Or.inl rfl) closed
    · have sum : thirdGap one two + 6 = largestGap one two := by
        unfold thirdGap largestGap
        split_ifs <;> omega
      have six : swappedFamily one two (thirdGap one two) 6 :=
        Or.inr ⟨Or.inl rfl, by decide⟩
      exact swap_fails_at_gap gapAbove missing _ _ sum (Or.inl rfl) six closed
  · intro shapes
    apply balanced_residues_swap
    rcases shapes with ⟨same, large⟩ | ⟨same, large⟩ | ⟨same, large⟩ | ⟨same, large⟩
    · exact Or.inl ⟨same, large, by simp [thirdGap, same]⟩
    · exact Or.inr (Or.inl ⟨same, large, by simp [thirdGap, same]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨same, large, by simp [thirdGap, same]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨same, large, by unfold thirdGap; split_ifs <;> omega⟩))


theorem multiplicity_three_residue_model {S : AddSubmonoid ℕ}
    (least : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} 3)
    (finite : (serradillaGaps S).Finite) :
    ∃ one two : ℕ, 0 < one ∧ 0 < two ∧
      ∀ value, value ∈ S ↔ inResidueFamily one two value := by
  classical
  obtain ⟨ceiling, upper⟩ := finite.bddAbove
  have upperMem (n : ℕ) (large : ceiling < n) : n ∈ S := by
    by_contra missing
    exact (not_le_of_gt large) (upper (show n ∈ serradillaGaps S from missing))
  have hasResidue (r : ℕ) (hr : r < 3) : ∃ n, n % 3 = r ∧ n ∈ S := by
    refine ⟨3 * (ceiling + 1) + r, by omega, upperMem _ (by omega)⟩
  let firstOne := Nat.find (hasResidue 1 (by decide))
  let firstTwo := Nat.find (hasResidue 2 (by decide))
  have oneSpec : firstOne % 3 = 1 ∧ firstOne ∈ S := Nat.find_spec (hasResidue 1 (by decide))
  have twoSpec : firstTwo % 3 = 2 ∧ firstTwo ∈ S := Nat.find_spec (hasResidue 2 (by decide))
  have oneLower : 3 ≤ firstOne := least.2 ⟨by omega, oneSpec.2⟩
  have twoLower : 3 ≤ firstTwo := least.2 ⟨by omega, twoSpec.2⟩
  have oneEq : 3 * (firstOne / 3) + 1 = firstOne := by omega
  have twoEq : 3 * (firstTwo / 3) + 2 = firstTwo := by omega
  have three : 3 ∈ S := least.1.2
  have multiples (quotient : ℕ) : 3 * quotient ∈ S := by
    simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using S.nsmul_mem three quotient
  have tail {first value : ℕ} (source : first ∈ S)
      (equal : first % 3 = value % 3) (large : first ≤ value) : value ∈ S := by
    have difference : value = first + 3 * ((value - first) / 3) := by omega
    rw [difference]
    exact S.add_mem source (multiples _)
  refine ⟨firstOne / 3, firstTwo / 3, by omega, by omega, ?_⟩
  intro value
  unfold inResidueFamily
  rw [oneEq, twoEq]
  constructor
  · intro h
    by_cases zero : value % 3 = 0
    · exact Or.inl zero
    by_cases one : value % 3 = 1
    · exact Or.inr (Or.inl ⟨one, Nat.find_min' (hasResidue 1 (by decide)) ⟨one, h⟩⟩)
    · have two : value % 3 = 2 := by omega
      exact Or.inr (Or.inr ⟨two, Nat.find_min' (hasResidue 2 (by decide)) ⟨two, h⟩⟩)
  · rintro (zero | ⟨one, oneBound⟩ | ⟨two, twoBound⟩)
    · have eq : value = 3 * (value / 3) := by omega
      exact eq ▸ multiples (value / 3)
    · exact tail oneSpec.2 (oneSpec.1.trans one.symm) oneBound
    · exact tail twoSpec.2 (twoSpec.1.trans two.symm) twoBound


private def residueEmbedding (r : ℕ) : ℕ ↪ ℕ :=
  ⟨fun n => 3 * n + r, fun a b equal => by
      change 3 * a + r = 3 * b + r at equal
      omega⟩

theorem residue_family_genus {S : AddSubmonoid ℕ} {one two : ℕ}
    (model : ∀ n, n ∈ S ↔ inResidueFamily one two n) :
    (serradillaGaps S).ncard = one + two := by
  let first := (Finset.range one).map (residueEmbedding 1)
  let second := (Finset.range two).map (residueEmbedding 2)
  have firstMem (n : ℕ) : n ∈ first ↔ n % 3 = 1 ∧ n < 3 * one + 1 := by
    simp only [first, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, equal⟩
      change 3 * i + 1 = n at equal
      omega
    · rintro ⟨remainder, bound⟩
      exact ⟨n / 3, by omega, by change 3 * (n / 3) + 1 = n; omega⟩
  have secondMem (n : ℕ) : n ∈ second ↔ n % 3 = 2 ∧ n < 3 * two + 2 := by
    simp only [second, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, equal⟩
      change 3 * i + 2 = n at equal
      omega
    · rintro ⟨remainder, bound⟩
      exact ⟨n / 3, by omega, by change 3 * (n / 3) + 2 = n; omega⟩
  have cover : serradillaGaps S = ↑(first ∪ second) := by
    ext n
    change (n ∉ S) ↔ n ∈ first ∪ second
    rw [model, Finset.mem_union, firstMem, secondMem]
    unfold inResidueFamily
    omega
  have apart : Disjoint first second := by
    rw [Finset.disjoint_left]
    intro n firstIn secondIn
    obtain ⟨h, _⟩ := (firstMem n).mp firstIn
    obtain ⟨k, _⟩ := (secondMem n).mp secondIn
    omega
  rw [cover, Set.ncard_coe_finset, Finset.card_union_of_disjoint apart]
  simp [first, second]

theorem residue_family_depth_of_balanced {S : AddSubmonoid ℕ} {one two : ℕ}
    (model : ∀ n, n ∈ S ↔ inResidueFamily one two n)
    (shape : balancedResidueCounts one two) :
    (serradillaDepthSet S (one + two)).ncard = (one + two - 2) / 3 := by
  unfold balancedResidueCounts at shape
  let multiples := (Finset.Icc 1 ((one + two - 2) / 3)).map (residueEmbedding 0)
  have data : serradillaDepthSet S (one + two) = ↑multiples := by
    ext n
    change (0 < n ∧ n ≤ one + two - 2 ∧ n ∈ S) ↔ n ∈ multiples
    rw [model]
    unfold inResidueFamily
    simp only [multiples, Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨pos, small, member⟩
      have remainder : n % 3 = 0 := by omega
      exact ⟨n / 3, ⟨by omega, by omega⟩,
        by change 3 * (n / 3) + 0 = n; omega⟩
    · rintro ⟨i, ⟨lo, hi⟩, equal⟩
      change 3 * i + 0 = n at equal
      exact ⟨by omega, by omega, Or.inl (by omega)⟩
  rw [data, Set.ncard_coe_finset]
  simp [multiples, Nat.card_Icc]

private theorem third_gap_unique {S : AddSubmonoid ℕ} {a b c u v w : ℕ}
    (left : c < b ∧ b < a ∧ a ∉ S ∧ b ∉ S ∧ c ∉ S ∧
      ∀ n, c < n → n ∉ S → n = a ∨ n = b)
    (right : w < v ∧ v < u ∧ u ∉ S ∧ v ∉ S ∧ w ∉ S ∧
      ∀ n, w < n → n ∉ S → n = u ∨ n = v) : c = w := by
  obtain ⟨cb, ba, aGap, bGap, cGap, leftCover⟩ := left
  obtain ⟨wv, vu, uGap, vGap, wGap, rightCover⟩ := right
  rcases lt_trichotomy c w with less | same | more
  · have first := leftCover w less wGap
    have second := leftCover v (less.trans wv) vGap
    have third := leftCover u ((less.trans wv).trans vu) uGap
    omega
  · exact same
  · have first := rightCover c more cGap
    have second := rightCover b (more.trans cb) bGap
    have third := rightCover a ((more.trans cb).trans ba) aGap
    omega

theorem frozen_multiplicity_three_eligibility {S : AddSubmonoid ℕ} {g r : ℕ}
    (gLarge : 5 ≤ g) (least : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} 3)
    (finite : (serradillaGaps S).Finite) (genus : (serradillaGaps S).ncard = g) :
    ∃ one two : ℕ, 0 < one ∧ 0 < two ∧ one + two = g ∧
      (∀ n, n ∈ S ↔ inResidueFamily one two n) ∧
      (serradillaEligible g r S ↔ balancedResidueCounts one two ∧ r = (g - 2) / 3) := by
  obtain ⟨one, two, posOne, posTwo, model⟩ := multiplicity_three_residue_model least finite
  have gEq : one + two = g := (residue_family_genus model).symm.trans genus
  have large : 5 ≤ one + two := gEq.symm ▸ gLarge
  have stops := residue_family_three_largest_gaps posOne posTwo large
  have stopsS : thirdGap one two < secondGap one two ∧
      secondGap one two < largestGap one two ∧
      largestGap one two ∉ S ∧ secondGap one two ∉ S ∧ thirdGap one two ∉ S ∧
      ∀ n, thirdGap one two < n → n ∉ S → n = largestGap one two ∨ n = secondGap one two := by
    simpa only [model] using stops
  have membership (n : ℕ) :
      n ∈ insert (thirdGap one two) ((S : Set ℕ) \ {3}) ↔
        swappedFamily one two (thirdGap one two) n := by
    simp [swappedFamily, model]
  have swaps := multiplicity_three_swap_iff posOne posTwo large
  refine ⟨one, two, posOne, posTwo, gEq, model, ?_⟩
  constructor
  · rintro ⟨_, depth, m, a, b, c, mLeast, _, gaps, closed⟩
    have thirdEq := third_gap_unique gaps stopsS
    have mEq : m = 3 := mLeast.unique least
    subst m c
    have shape := swaps.mp (fun a b ha hb =>
      (membership _).mp (closed a b ((membership _).mpr ha) ((membership _).mpr hb)))
    have exactDepth := residue_family_depth_of_balanced model shape
    rw [gEq, depth] at exactDepth
    exact ⟨shape, exactDepth⟩
  · rintro ⟨shape, rEq⟩
    have depth := residue_family_depth_of_balanced model shape
    rw [gEq, ← rEq] at depth
    refine ⟨⟨finite, genus⟩, depth, 3, largestGap one two, secondGap one two,
      thirdGap one two, least, by omega, stopsS, ?_⟩
    dsimp only
    intro a b ha hb
    exact (membership _).mpr (swaps.mpr shape a b ((membership _).mp ha) ((membership _).mp hb))

theorem balanced_residue_family_eligible {one two : ℕ}
    (shape : balancedResidueCounts one two) :
    ∃ S : AddSubmonoid ℕ, IsLeast {n : ℕ | 0 < n ∧ n ∈ S} 3 ∧
      (∀ n, n ∈ S ↔ inResidueFamily one two n) ∧
      serradillaEligible (one + two) ((one + two - 2) / 3) S := by
  have formulas := shape
  unfold balancedResidueCounts at formulas
  let S := residueFamily one two (by omega) (by omega)
  have model (n : ℕ) : n ∈ S ↔ inResidueFamily one two n := Iff.rfl
  have least : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} 3 := by
    constructor
    · exact ⟨by decide, (model 3).mpr (Or.inl rfl)⟩
    · intro n hn
      have nPos := hn.1
      have member := (model n).mp hn.2
      unfold inResidueFamily at member
      omega
  have finite : (serradillaGaps S).Finite := by
    apply (Set.finite_Iic (3 * one + 3 * two + 2)).subset
    intro n missing
    change n ∉ S at missing
    rw [model] at missing
    unfold inResidueFamily at missing
    change n ≤ _
    omega
  have large : 5 ≤ one + two := by omega
  have gaps := residue_family_three_largest_gaps (by omega : 0 < one)
    (by omega : 0 < two) large
  have swap := (multiplicity_three_swap_iff (by omega : 0 < one)
    (by omega : 0 < two) large).mpr shape
  refine ⟨S, least, model, ⟨finite, residue_family_genus model⟩,
    residue_family_depth_of_balanced model shape, 3, largestGap one two, secondGap one two,
    thirdGap one two, least, by omega, ?_, ?_⟩
  · simpa only [model] using gaps
  · dsimp only
    intro a b ha hb
    simpa only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe,
      model, swappedFamily] using
      swap a b (by simpa [swappedFamily, model] using ha)
        (by simpa [swappedFamily, model] using hb)

end TriOrdinarization

#print axioms TriOrdinarization.residue_family_closure
#print axioms TriOrdinarization.balanced_residues_swap
#print axioms TriOrdinarization.multiplicity_three_swap_iff
#print axioms TriOrdinarization.multiplicity_three_residue_model
#print axioms TriOrdinarization.frozen_multiplicity_three_eligibility
#print axioms TriOrdinarization.balanced_residue_family_eligible
