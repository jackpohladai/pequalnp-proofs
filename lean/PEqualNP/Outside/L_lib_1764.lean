import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1764_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

section ColorHeight

def stepZ (a b : Fin 3) : Int :=
  if (a.val + 1) % 3 = b.val then 1 else -1

theorem stepZ_pm (a b : Fin 3) : stepZ a b = 1 ∨ stepZ a b = -1 := by
  unfold stepZ
  split_ifs <;> simp

theorem stepZ_mod (a b : Fin 3) (hne : a ≠ b) :
    ((a.val : Int) + stepZ a b) % 3 = b.val := by
  fin_cases a <;> fin_cases b <;> simp_all [stepZ]

theorem mod_add_stepZ (x : Int) (a b : Fin 3) (hx : x % 3 = a.val) (hne : a ≠ b) :
    (x + stepZ a b) % 3 = b.val := by
  have h := stepZ_mod a b hne
  have ha : (a.val : Int) < 3 := Int.ofNat_lt.2 a.isLt
  have hb : (b.val : Int) < 3 := Int.ofNat_lt.2 b.isLt
  have hs := stepZ_pm a b
  omega

theorem stepZ_eq_one_iff (a b : Fin 3) (hne : a ≠ b) :
    stepZ a b = 1 ↔ b.val = (a.val + 1) % 3 := by
  fin_cases a <;> fin_cases b <;> simp_all [stepZ]

theorem stepZ_eq_neg_one_iff (a b : Fin 3) (hne : a ≠ b) :
    stepZ a b = -1 ↔ b.val = (a.val + 2) % 3 := by
  fin_cases a <;> fin_cases b <;> simp_all [stepZ]

theorem abs_min_sub_min_le (a b c d : Int) (hac : |a - c| ≤ 1) (hbd : |b - d| ≤ 1) :
    |min a b - min c d| ≤ 1 := by
  rw [abs_le] at hac hbd ⊢
  rcases min_cases a b with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases min_cases c d with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  constructor <;> omega

theorem abs_sub_abs_le (x y : Int) (h : |x - y| ≤ 1) : ∀ z : Int, abs (|x - z| - |y - z|) ≤ 1 := by
  intro z
  rw [abs_le] at h ⊢
  rcases abs_cases (x - z) with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases abs_cases (y - z) with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
  constructor <;> omega

theorem abs_sub_emod_two (a b : Int) : |a - b| % 2 = (a + b) % 2 := by
  rcases le_or_gt b a with h | h
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_neg (by omega)]; omega

theorem stepZ_square (a00 a01 a10 a11 : Fin 3)
    (h1 : a00 ≠ a01) (h2 : a00 ≠ a10) (h3 : a01 ≠ a11) (h4 : a10 ≠ a11) :
    stepZ a00 a01 + stepZ a01 a11 = stepZ a00 a10 + stepZ a10 a11 := by
  fin_cases a00 <;> fin_cases a01 <;> fin_cases a10 <;> fin_cases a11 <;>
    simp_all [stepZ]

def bCol (h : Nat) (c : Fin 3) (k : Fin (h + 1)) : Fin 3 :=
  ⟨(c.val + 2 * k.val + 2 * h) % 3, by omega⟩

def cOf (h : Nat) (b : Fin 3) (k : Fin (h + 1)) : Fin 3 :=
  ⟨(b.val + k.val + h) % 3, by omega⟩

theorem bCol_eq_iff (h : Nat) (c b : Fin 3) (k : Fin (h + 1)) :
    bCol h c k = b ↔ c = cOf h b k := by
  simp only [bCol, cOf, Fin.ext_iff]
  omega

def trans (h : Nat) (c : Fin 3) (k : Fin (h + 1)) (c' : Fin 3) (k' : Fin (h + 1)) : Prop :=
  (c'.val = (c.val + 1) % 3 ∧ (k'.val = k.val ∨ k'.val + 1 = k.val)) ∨
  (c'.val = (c.val + 2) % 3 ∧ (k'.val = k.val ∨ k.val + 1 = k'.val))

def row0 {h l : Nat} (f : Fin (h + 1) × Fin (l + 1) → Fin 3) : Nat → Int
  | 0 => (f (0, 0)).val
  | j + 1 =>
    if hj : j + 1 ≤ l then
      row0 f j + stepZ (f (0, ⟨j, by omega⟩)) (f (0, ⟨j + 1, by omega⟩))
    else 0

def liftH {h l : Nat} (f : Fin (h + 1) × Fin (l + 1) → Fin 3) : Nat → Nat → Int
  | 0, j => row0 f j
  | i + 1, j =>
    if hi : i + 1 ≤ h then
      if hj : j ≤ l then
        liftH f i j + stepZ (f (⟨i, by omega⟩, ⟨j, by omega⟩)) (f (⟨i + 1, by omega⟩, ⟨j, by omega⟩))
      else 0
    else 0

theorem row0_mod {h l : Nat} (f : Fin (h + 1) × Fin (l + 1) → Fin 3)
    (hrow : ∀ j (hj : j + 1 ≤ l), f (0, ⟨j, by omega⟩) ≠ f (0, ⟨j + 1, by omega⟩))
    (j : Nat) (hj : j ≤ l) :
    row0 f j % 3 = (f (0, ⟨j, by omega⟩)).val := by
  induction j with
  | zero =>
    simp only [row0]
    have : (⟨0, by omega⟩ : Fin (l + 1)) = 0 := rfl
    rw [this]
    omega
  | succ j ih =>
    simp only [row0, dif_pos hj]
    exact mod_add_stepZ (row0 f j) _ _ (ih (by omega)) (hrow j hj)

theorem liftH_mod {h l : Nat} (f : Fin (h + 1) × Fin (l + 1) → Fin 3)
    (hrow : ∀ j (hj : j + 1 ≤ l), f (0, ⟨j, by omega⟩) ≠ f (0, ⟨j + 1, by omega⟩))
    (hcol : ∀ i (hi : i + 1 ≤ h) j (hj : j ≤ l),
      f (⟨i, by omega⟩, ⟨j, by omega⟩) ≠ f (⟨i + 1, by omega⟩, ⟨j, by omega⟩))
    (i j : Nat) (hi : i ≤ h) (hj : j ≤ l) :
    liftH f i j % 3 = (f (⟨i, by omega⟩, ⟨j, by omega⟩)).val := by
  induction i with
  | zero =>
    simp only [liftH]
    exact row0_mod f hrow j hj
  | succ i ih =>
    simp only [liftH, dif_pos hi, dif_pos hj]
    exact mod_add_stepZ (liftH f i j) _ _ (ih (by omega)) (hcol i hi j hj)

theorem liftH_vstep {h l : Nat} (f : Fin (h + 1) × Fin (l + 1) → Fin 3)
    (i j : Nat) (hi : i + 1 ≤ h) (hj : j ≤ l) :
    liftH f (i + 1) j - liftH f i j =
      stepZ (f (⟨i, by omega⟩, ⟨j, by omega⟩)) (f (⟨i + 1, by omega⟩, ⟨j, by omega⟩)) := by
  simp only [liftH, dif_pos hi, dif_pos hj]
  omega

theorem liftH_hstep {h l : Nat} (f : Fin (h + 1) × Fin (l + 1) → Fin 3)
    (hrow : ∀ i (hi : i ≤ h) j (hj : j + 1 ≤ l),
      f (⟨i, by omega⟩, ⟨j, by omega⟩) ≠ f (⟨i, by omega⟩, ⟨j + 1, by omega⟩))
    (hcol : ∀ i (hi : i + 1 ≤ h) j (hj : j ≤ l),
      f (⟨i, by omega⟩, ⟨j, by omega⟩) ≠ f (⟨i + 1, by omega⟩, ⟨j, by omega⟩))
    (i j : Nat) (hi : i ≤ h) (hj : j + 1 ≤ l) :
    liftH f i (j + 1) - liftH f i j =
      stepZ (f (⟨i, by omega⟩, ⟨j, by omega⟩)) (f (⟨i, by omega⟩, ⟨j + 1, by omega⟩)) := by
  induction i with
  | zero =>
    simp only [liftH, row0, dif_pos hj]
    have heq0 : (⟨0, Nat.zero_lt_succ h⟩ : Fin (h + 1)) = 0 := rfl
    rw [heq0]
    omega
  | succ i ih =>
    have h1 := liftH_vstep f i j hi (by omega)
    have h2 := liftH_vstep f i (j + 1) hi hj
    have h3 := ih (by omega)
    have hsq := stepZ_square
      (f (⟨i, by omega⟩, ⟨j, by omega⟩))
      (f (⟨i, by omega⟩, ⟨j + 1, by omega⟩))
      (f (⟨i + 1, by omega⟩, ⟨j, by omega⟩))
      (f (⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩))
      (hrow i (by omega) j hj)
      (hcol i hi j (by omega))
      (hcol i hi (j + 1) hj)
      (hrow (i + 1) hi j hj)
    omega

theorem liftH_diff_form {h l : Nat} (f : Fin (h + 1) × Fin (l + 1) → Fin 3)
    (i j : Nat) (hi : i ≤ h) (hj : j ≤ l) :
    ∃ k : Fin (i + 1), liftH f i j - liftH f 0 j = 2 * (k.val : Int) - i := by
  induction i with
  | zero =>
    exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih (by omega)
    have hv := liftH_vstep f i j hi hj
    rcases stepZ_pm (f (⟨i, by omega⟩, ⟨j, by omega⟩)) (f (⟨i + 1, by omega⟩, ⟨j, by omega⟩)) with hs | hs
    · refine ⟨⟨k.val + 1, by omega⟩, ?_⟩
      simp only []
      omega
    · refine ⟨⟨k.val, by omega⟩, ?_⟩
      simp only []
      omega

theorem proper_to_path {h l : Nat}
    (adj : Fin (h + 1) × Fin (l + 1) → Fin (h + 1) × Fin (l + 1) → Prop)
    (hadj : ∀ a b, adj a b ↔
      (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
      (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val)))
    (f : Fin (h + 1) × Fin (l + 1) → Fin 3)
    (hf : ∀ a b, adj a b → f a ≠ f b) :
    ∃ path : Fin (l + 1) → Fin 3 × Fin (h + 1),
      (∀ j : Fin (l + 1), (path j).1 = f (0, j) ∧ bCol h (path j).1 (path j).2 = f (Fin.last h, j)) ∧
      (∀ j (hj : j + 1 ≤ l),
        trans h (path ⟨j, by omega⟩).1 (path ⟨j, by omega⟩).2
          (path ⟨j + 1, by omega⟩).1 (path ⟨j + 1, by omega⟩).2) := by
  have hrow : ∀ i (hi : i ≤ h) j (hj : j + 1 ≤ l),
      f (⟨i, by omega⟩, ⟨j, by omega⟩) ≠ f (⟨i, by omega⟩, ⟨j + 1, by omega⟩) := by
    intro i hi j hj
    apply hf
    rw [hadj]
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hcol : ∀ i (hi : i + 1 ≤ h) j (hj : j ≤ l),
      f (⟨i, by omega⟩, ⟨j, by omega⟩) ≠ f (⟨i + 1, by omega⟩, ⟨j, by omega⟩) := by
    intro i hi j hj
    apply hf
    rw [hadj]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  have hk : ∀ j : Fin (l + 1),
      ∃ k : Fin (h + 1), liftH f h j.val - liftH f 0 j.val = 2 * (k.val : Int) - h :=
    fun j => liftH_diff_form f h j.val le_rfl (by omega)
  choose kv hkv using hk
  refine ⟨fun j => (f (0, j), kv j), ?_, ?_⟩
  · intro j
    refine ⟨rfl, ?_⟩
    have hm0 := liftH_mod f (fun j hj => hrow 0 (Nat.zero_le h) j hj) hcol 0 j.val (Nat.zero_le h) (by omega)
    have hmh := liftH_mod f (fun j hj => hrow 0 (Nat.zero_le h) j hj) hcol h j.val le_rfl (by omega)
    have hkd := hkv j
    have heq0 : (⟨0, Nat.zero_lt_succ h⟩ : Fin (h + 1)) = 0 := rfl
    have heqh : (⟨h, Nat.lt_succ_self h⟩ : Fin (h + 1)) = Fin.last h := rfl
    have heqj : (⟨j.val, j.isLt⟩ : Fin (l + 1)) = j := Fin.eta j j.isLt
    rw [heq0, heqj] at hm0
    rw [heqh, heqj] at hmh
    simp only [bCol, Fin.ext_iff]
    omega
  · intro j hj
    have hT := liftH_hstep f hrow hcol 0 j (Nat.zero_le h) hj
    have hB := liftH_hstep f hrow hcol h j le_rfl hj
    have hk0 := hkv ⟨j, by omega⟩
    have hk1 := hkv ⟨j + 1, by omega⟩
    dsimp only [Fin.val_mk] at hk0 hk1
    have heq0 : (⟨0, Nat.zero_lt_succ h⟩ : Fin (h + 1)) = 0 := rfl
    have hneqT : f (0, ⟨j, by omega⟩) ≠ f (0, ⟨j + 1, by omega⟩) := by
      simpa [heq0] using hrow 0 (Nat.zero_le h) j hj
    rw [heq0] at hT
    simp only [trans]
    rcases stepZ_pm (f (0, ⟨j, by omega⟩)) (f (0, ⟨j + 1, by omega⟩)) with hTp | hTp <;>
    rcases stepZ_pm (f (⟨h, by omega⟩, ⟨j, by omega⟩)) (f (⟨h, by omega⟩, ⟨j + 1, by omega⟩)) with hBp | hBp
    · left
      refine ⟨(stepZ_eq_one_iff _ _ hneqT).1 hTp, Or.inl ?_⟩
      omega
    · left
      refine ⟨(stepZ_eq_one_iff _ _ hneqT).1 hTp, Or.inr ?_⟩
      omega
    · right
      refine ⟨(stepZ_eq_neg_one_iff _ _ hneqT).1 hTp, Or.inr ?_⟩
      omega
    · right
      refine ⟨(stepZ_eq_neg_one_iff _ _ hneqT).1 hTp, Or.inl ?_⟩
      omega

def phiT {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1)) : Nat → Int
  | 0 => ((path 0).1).val
  | j + 1 =>
    if hj : j + 1 ≤ l then
      phiT path j + (if (path ⟨j + 1, by omega⟩).1.val = ((path ⟨j, by omega⟩).1.val + 1) % 3 then 1 else -1)
    else 0

def phiB {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1)) (j : Nat) : Int :=
  if hj : j ≤ l then phiT path j + (2 * ((path ⟨j, by omega⟩).2.val : Int) - h) else 0

theorem phiT_mod {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (htrans : ∀ j (hj : j + 1 ≤ l),
      trans h (path ⟨j, by omega⟩).1 (path ⟨j, by omega⟩).2
        (path ⟨j + 1, by omega⟩).1 (path ⟨j + 1, by omega⟩).2)
    (j : Nat) (hj : j ≤ l) :
    phiT path j % 3 = ((path ⟨j, by omega⟩).1.val : Int) := by
  induction j with
  | zero =>
    simp only [phiT]
    have : (⟨0, by omega⟩ : Fin (l + 1)) = 0 := rfl
    rw [this]
    omega
  | succ j ih =>
    simp only [phiT, dif_pos hj]
    have hih := ih (by omega)
    rcases htrans j hj with ⟨hc, _⟩ | ⟨hc, _⟩
    · rw [if_pos hc]
      omega
    · have hne : (path ⟨j + 1, by omega⟩).1.val ≠ ((path ⟨j, by omega⟩).1.val + 1) % 3 := by omega
      rw [if_neg hne]
      omega

theorem phiT_step {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (j : Nat) (hj : j + 1 ≤ l) :
    phiT path (j + 1) - phiT path j = 1 ∨ phiT path (j + 1) - phiT path j = -1 := by
  simp only [phiT, dif_pos hj]
  split_ifs <;> omega

theorem phiB_step {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (htrans : ∀ j (hj : j + 1 ≤ l),
      trans h (path ⟨j, by omega⟩).1 (path ⟨j, by omega⟩).2
        (path ⟨j + 1, by omega⟩).1 (path ⟨j + 1, by omega⟩).2)
    (j : Nat) (hj : j + 1 ≤ l) :
    phiB path (j + 1) - phiB path j = 1 ∨ phiB path (j + 1) - phiB path j = -1 := by
  simp only [phiB, dif_pos hj, dif_pos (Nat.le_of_succ_le hj), phiT]
  rcases htrans j hj with ⟨hc, hk | hk⟩ | ⟨hc, hk | hk⟩
  · rw [if_pos hc]; left; omega
  · rw [if_pos hc]; right; omega
  · have hne : (path ⟨j + 1, by omega⟩).1.val ≠ ((path ⟨j, by omega⟩).1.val + 1) % 3 := by omega
    rw [if_neg hne]; right; omega
  · have hne : (path ⟨j + 1, by omega⟩).1.val ≠ ((path ⟨j, by omega⟩).1.val + 1) % 3 := by omega
    rw [if_neg hne]; left; omega

theorem seq_lip (g : Nat → Int) (n : Nat)
    (hs : ∀ j, j + 1 ≤ n → g (j + 1) - g j = 1 ∨ g (j + 1) - g j = -1) :
    ∀ a b : Nat, a ≤ n → b ≤ n → |g a - g b| ≤ |(a : Int) - b| := by
  have hwalk : ∀ d a : Nat, a + d ≤ n → |g (a + d) - g a| ≤ d := by
    intro d
    induction d with
    | zero => intro a _; simp
    | succ d ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := hs (a + d) (by omega)
      have ha' : a + (d + 1) = a + d + 1 := Nat.add_assoc a d 1
      rw [ha', abs_le]
      rw [abs_le] at h1
      constructor <;> omega
  intro a b ha hb
  rcases le_or_gt a b with hab | hab
  · have h := hwalk (b - a) a (by omega)
    rw [show a + (b - a) = b by omega, abs_le] at h
    have hba : ((b - a : Nat) : Int) = (b : Int) - a := Int.ofNat_sub hab
    rw [abs_of_nonpos (show (a : Int) - b ≤ 0 by omega), abs_le]
    constructor <;> omega
  · have h := hwalk (a - b) b (by omega)
    rw [show b + (a - b) = a by omega, abs_le] at h
    have hab' : ((a - b : Nat) : Int) = (a : Int) - b := Int.ofNat_sub (le_of_lt hab)
    rw [abs_of_pos (show (0 : Int) < (a : Int) - b by omega), abs_le]
    constructor <;> omega

theorem phiT_parity {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (j : Nat) (hj : j ≤ l) :
    phiT path j % 2 = (((path 0).1.val : Int) + j) % 2 := by
  induction j with
  | zero =>
    simp only [phiT]
    omega
  | succ j ih =>
    have hih := ih (by omega)
    rcases phiT_step path j hj with hs | hs <;> omega

def candH {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (i : Fin (h + 1)) (j : Fin (l + 1)) (j' : Fin (l + 1)) : Int :=
  min (phiT path j'.val + i.val + |(j.val : Int) - j'.val|)
      (phiB path j'.val + (h - i.val) + |(j.val : Int) - j'.val|)

def fillH {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (i : Fin (h + 1)) (j : Fin (l + 1)) : Int :=
  Finset.univ.inf' Finset.univ_nonempty (candH path i j)

theorem fillH_top {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (htrans : ∀ j (hj : j + 1 ≤ l),
      trans h (path ⟨j, by omega⟩).1 (path ⟨j, by omega⟩).2
        (path ⟨j + 1, by omega⟩).1 (path ⟨j + 1, by omega⟩).2)
    (j : Fin (l + 1)) :
    fillH path 0 j = phiT path j.val := by
  apply le_antisymm
  · refine (Finset.inf'_le (candH path 0 j) (Finset.mem_univ j)).trans ?_
    simp only [candH, Fin.val_zero]
    exact (min_le_left _ _).trans (by simp)
  · refine Finset.le_inf' Finset.univ_nonempty (candH path 0 j) fun j' _ => ?_
    have hT := seq_lip (phiT path) l (phiT_step path) j.val j'.val (by omega) (by omega)
    have hB : phiT path j'.val ≤ phiB path j'.val + h := by
      simp only [phiB, dif_pos (show j'.val ≤ l by omega)]
      omega
    simp only [candH, Fin.val_zero]
    rw [abs_le] at hT
    rcases min_cases (phiT path j'.val + (0 : Nat) + |(j.val : Int) - j'.val|)
        (phiB path j'.val + (h - (0 : Nat)) + |(j.val : Int) - j'.val|) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      omega

theorem fillH_bot {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (htrans : ∀ j (hj : j + 1 ≤ l),
      trans h (path ⟨j, by omega⟩).1 (path ⟨j, by omega⟩).2
        (path ⟨j + 1, by omega⟩).1 (path ⟨j + 1, by omega⟩).2)
    (j : Fin (l + 1)) :
    fillH path (Fin.last h) j = phiB path j.val := by
  apply le_antisymm
  · refine (Finset.inf'_le (candH path (Fin.last h) j) (Finset.mem_univ j)).trans ?_
    simp only [candH, Fin.val_last]
    exact (min_le_right _ _).trans (by simp)
  · refine Finset.le_inf' Finset.univ_nonempty (candH path (Fin.last h) j) fun j' _ => ?_
    have hB := seq_lip (phiB path) l (phiB_step path htrans) j.val j'.val (by omega) (by omega)
    have hT : phiB path j'.val ≤ phiT path j'.val + h := by
      simp only [phiB, dif_pos (show j'.val ≤ l by omega)]
      have : (path j').2.val ≤ h := by omega
      omega
    simp only [candH, Fin.val_last]
    rw [abs_le] at hB
    rcases min_cases (phiT path j'.val + (h : Int) + |(j.val : Int) - j'.val|)
        (phiB path j'.val + ((h : Int) - h) + |(j.val : Int) - j'.val|) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      omega

theorem candH_lip {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (i1 i2 : Fin (h + 1)) (j1 j2 : Fin (l + 1))
    (hadj : (i1 = i2 ∧ (j1.val + 1 = j2.val ∨ j2.val + 1 = j1.val)) ∨
            (j1 = j2 ∧ (i1.val + 1 = i2.val ∨ i2.val + 1 = i1.val)))
    (j' : Fin (l + 1)) :
    |candH path i1 j1 j' - candH path i2 j2 j'| ≤ 1 := by
  simp only [candH]
  apply abs_min_sub_min_le
  · rcases hadj with ⟨rfl, hj | hj⟩ | ⟨rfl, hi | hi⟩
    · have : (j1.val : Int) + 1 = j2.val := by exact_mod_cast hj
      have habs := abs_sub_abs_le j1.val j2.val (by rw [abs_le]; omega) j'.val
      rw [abs_le] at habs ⊢; constructor <;> omega
    · have : (j2.val : Int) + 1 = j1.val := by exact_mod_cast hj
      have habs := abs_sub_abs_le j1.val j2.val (by rw [abs_le]; omega) j'.val
      rw [abs_le] at habs ⊢; constructor <;> omega
    · have : (i1.val : Int) + 1 = i2.val := by exact_mod_cast hi
      rw [abs_le]; constructor <;> omega
    · have : (i2.val : Int) + 1 = i1.val := by exact_mod_cast hi
      rw [abs_le]; constructor <;> omega
  · rcases hadj with ⟨rfl, hj | hj⟩ | ⟨rfl, hi | hi⟩
    · have : (j1.val : Int) + 1 = j2.val := by exact_mod_cast hj
      have habs := abs_sub_abs_le j1.val j2.val (by rw [abs_le]; omega) j'.val
      rw [abs_le] at habs ⊢; constructor <;> omega
    · have : (j2.val : Int) + 1 = j1.val := by exact_mod_cast hj
      have habs := abs_sub_abs_le j1.val j2.val (by rw [abs_le]; omega) j'.val
      rw [abs_le] at habs ⊢; constructor <;> omega
    · have : (i1.val : Int) + 1 = i2.val := by exact_mod_cast hi
      rw [abs_le]; constructor <;> omega
    · have : (i2.val : Int) + 1 = i1.val := by exact_mod_cast hi
      rw [abs_le]; constructor <;> omega

theorem fillH_lip {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (i1 i2 : Fin (h + 1)) (j1 j2 : Fin (l + 1))
    (hadj : (i1 = i2 ∧ (j1.val + 1 = j2.val ∨ j2.val + 1 = j1.val)) ∨
            (j1 = j2 ∧ (i1.val + 1 = i2.val ∨ i2.val + 1 = i1.val))) :
    |fillH path i1 j1 - fillH path i2 j2| ≤ 1 := by
  have h1 : fillH path i1 j1 ≤ fillH path i2 j2 + 1 := by
    obtain ⟨j', _, hj'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (candH path i2 j2)
    have hle : fillH path i1 j1 ≤ candH path i1 j1 j' :=
      Finset.inf'_le (candH path i1 j1) (Finset.mem_univ j')
    have hcl := candH_lip path i1 i2 j1 j2 hadj j'
    rw [abs_le] at hcl
    have hfill : fillH path i2 j2 = candH path i2 j2 j' := hj'
    omega
  have h2 : fillH path i2 j2 ≤ fillH path i1 j1 + 1 := by
    obtain ⟨j', _, hj'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (candH path i1 j1)
    have hle : fillH path i2 j2 ≤ candH path i2 j2 j' :=
      Finset.inf'_le (candH path i2 j2) (Finset.mem_univ j')
    have hcl := candH_lip path i1 i2 j1 j2 hadj j'
    rw [abs_le] at hcl
    have hfill : fillH path i1 j1 = candH path i1 j1 j' := hj'
    omega
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem fillH_parity {h l : Nat} (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (i : Fin (h + 1)) (j : Fin (l + 1)) :
    fillH path i j % 2 = (((path 0).1.val : Int) + i.val + j.val) % 2 := by
  obtain ⟨j', _, hj'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (candH path i j)
  have hfill : fillH path i j = candH path i j j' := hj'
  rw [hfill]
  have hp := phiT_parity path j'.val (by omega)
  have habs := abs_sub_emod_two (j.val : Int) (j'.val : Int)
  simp only [candH, phiB]
  by_cases hcond : j'.val ≤ l
  · simp only [dif_pos hcond]
    rcases le_total (phiT path j'.val + i.val + |(j.val : Int) - j'.val|)
        (phiT path j'.val + (2 * ((path ⟨j', Nat.lt_succ_of_le hcond⟩).2.val : Int) - h) + (h - i.val) + |(j.val : Int) - j'.val|) with hm | hm
    · rw [min_eq_left hm, Int.add_emod, Int.add_emod (phiT path j'.val), hp, habs]; omega
    · rw [min_eq_right hm, Int.add_emod, Int.add_emod (phiT path j'.val + _),
        Int.add_emod (phiT path j'.val), hp, habs]; omega
  · exact False.elim (hcond (Nat.lt_succ_iff.1 j'.isLt))

theorem path_to_proper {h l : Nat}
    (adj : Fin (h + 1) × Fin (l + 1) → Fin (h + 1) × Fin (l + 1) → Prop)
    (hadj : ∀ a b, adj a b ↔
      (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
      (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val)))
    (path : Fin (l + 1) → Fin 3 × Fin (h + 1))
    (htrans : ∀ j (hj : j + 1 ≤ l),
      trans h (path ⟨j, by omega⟩).1 (path ⟨j, by omega⟩).2
        (path ⟨j + 1, by omega⟩).1 (path ⟨j + 1, by omega⟩).2) :
    ∃ f : Fin (h + 1) × Fin (l + 1) → Fin 3,
      (∀ a b, adj a b → f a ≠ f b) ∧
      ∀ j : Fin (l + 1), f (0, j) = (path j).1 ∧ f (Fin.last h, j) = bCol h (path j).1 (path j).2 := by
  let f : Fin (h + 1) × Fin (l + 1) → Fin 3 := fun v =>
    ⟨(fillH path v.1 v.2 % 3).toNat, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro a b hab
    have hl := fillH_lip path a.1 b.1 a.2 b.2 ((hadj a b).1 hab)
    rw [abs_le] at hl
    have hpa := fillH_parity path a.1 a.2
    have hpb := fillH_parity path b.1 b.2
    have hpar : fillH path a.1 a.2 % 2 ≠ fillH path b.1 b.2 % 2 := by
      rcases (hadj a b).1 hab with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · rw [hpa, hpb, h1]; omega
      · rw [hpa, hpb, h1]; omega
      · rw [hpa, hpb, h1]; omega
      · rw [hpa, hpb, h1]; omega
    intro heq
    have hv : (fillH path a.1 a.2 % 3).toNat = (fillH path b.1 b.2 % 3).toNat :=
      congrArg Fin.val heq
    have hmod3 : fillH path a.1 a.2 % 3 = fillH path b.1 b.2 % 3 := by
      have ha0 : 0 ≤ fillH path a.1 a.2 % 3 := Int.emod_nonneg _ (by decide)
      have hb0 : 0 ≤ fillH path b.1 b.2 % 3 := Int.emod_nonneg _ (by decide)
      omega
    omega
  · intro j
    have hm := phiT_mod path htrans j.val (by omega)
    have heqj : (⟨j.val, j.isLt⟩ : Fin (l + 1)) = j := Fin.eta j j.isLt
    rw [heqj] at hm
    refine ⟨?_, ?_⟩
    · simp only [f, fillH_top path htrans j, hm, Fin.ext_iff]
      omega
    · simp only [f, fillH_bot path htrans j, phiB, dif_pos (show j.val ≤ l by omega), bCol, Fin.ext_iff]
      rw [heqj]
      omega

end ColorHeight

section InputLayout

theorem flatten_ofFn_getElem?_eq {α : Type} (m : Nat) (hm : 0 < m)
    (L : List (List α)) (hlen : ∀ r ∈ L, r.length = m)
    (j : Nat) (hj : j < L.length) (c : Nat) (hc : c < m) :
    L.flatten[m * j + c]? = some (L[j][c]'(by rw [hlen _ (List.getElem_mem hj)]; exact hc)) := by
  induction L generalizing j with
  | nil => simp at hj
  | cons r rest ih =>
    have hr : r.length = m := hlen r (List.mem_cons_self ..)
    cases j with
    | zero =>
      simp only [List.flatten_cons, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
      rw [List.getElem?_append_left (by rw [hr]; exact hc)]
      rw [List.getElem?_eq_getElem (by rw [hr]; exact hc)]
    | succ j =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hmul : m ≤ m * (j + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos j)
      rw [List.getElem?_append_right (by rw [hr]; omega)]
      have heq : m * (j + 1) + c - r.length = m * j + c := by
        rw [hr, Nat.mul_add, Nat.mul_one]; omega
      rw [heq]
      exact ih (fun r' hr' => hlen r' (List.mem_cons_of_mem _ hr')) j (by simp at hj; omega)

theorem sideWordLen {l : Nat} (A : Fin (l + 1) → Fin 3 → Bool) :
    ((List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten).length = 3 * (l + 1) := by
  rw [List.length_flatten]
  have hmap : (List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).map List.length =
      List.replicate (l + 1) 3 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.getElem_map, List.getElem_ofFn, List.length_ofFn, List.getElem_replicate]
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

theorem input_A {l : Nat} (A B : Fin (l + 1) → Fin 3 → Bool) (j : Fin (l + 1)) (c : Fin 3) :
    ((List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten ++
      (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j))).flatten ++ [false, true]).getD
      (3 * j.val + c.val) false = A j c := by
  have hla := sideWordLen A
  have hlt : 3 * j.val + c.val < ((List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten).length := by
    rw [hla]; omega
  rw [List.append_assoc, List.getD_append _ _ _ _ hlt, List.getD_eq_getElem?_getD]
  have hfg := flatten_ofFn_getElem?_eq 3 (by omega)
    (List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j)))
    (by intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨j', rfl⟩ := hr; simp)
    j.val (by simp only [List.length_ofFn]; exact j.isLt) c.val c.isLt
  rw [hfg]
  simp only [List.getElem_ofFn, Fin.eta]
  rfl

theorem input_B {l : Nat} (A B : Fin (l + 1) → Fin 3 → Bool) (j : Fin (l + 1)) (c : Fin 3) :
    ((List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten ++
      (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j))).flatten ++ [false, true]).getD
      (3 * (l + 1) + 3 * j.val + c.val) false = B j c := by
  have hla := sideWordLen A
  have hlb := sideWordLen B
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [hla]; omega)]
  have hsub : 3 * (l + 1) + 3 * j.val + c.val -
      ((List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten).length = 3 * j.val + c.val := by
    rw [hla]; omega
  rw [hsub, List.getD_append _ _ _ _ (by rw [hlb]; omega), List.getD_eq_getElem?_getD]
  have hfg := flatten_ofFn_getElem?_eq 3 (by omega)
    (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j)))
    (by intro r hr; simp only [List.mem_ofFn] at hr; obtain ⟨j', rfl⟩ := hr; simp)
    j.val (by simp only [List.length_ofFn]; exact j.isLt) c.val c.isLt
  rw [hfg]
  simp only [List.getElem_ofFn, Fin.eta]
  rfl

theorem input_false {l : Nat} (A B : Fin (l + 1) → Fin 3 → Bool) :
    ((List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten ++
      (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j))).flatten ++ [false, true]).getD
      (6 * (l + 1)) false = false := by
  have hla := sideWordLen A
  have hlb := sideWordLen B
  have hlen : ((List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten ++
      (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j))).flatten).length = 6 * (l + 1) := by
    rw [List.length_append, hla, hlb]; omega
  rw [List.getD_append_right _ _ _ _ (by rw [hlen])]
  rw [hlen, Nat.sub_self]
  rfl

theorem input_len {l : Nat} (A B : Fin (l + 1) → Fin 3 → Bool) :
    ((List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten ++
      (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j))).flatten ++ [false, true]).length =
      6 * (l + 1) + 2 := by
  rw [List.length_append, List.length_append, sideWordLen A, sideWordLen B]
  simp only [List.length_cons, List.length_nil]
  omega

end InputLayout

section CircuitBuilder

def evalW (x : List Bool) (G : List Gate) (w : Nat) : Bool :=
  (Circuit.wires ⟨G, 0⟩ x).getD w false

theorem wiresSnoc' (G : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨G ++ [g], 0⟩ x = Circuit.wires ⟨G, 0⟩ x ++
      [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨G, 0⟩ x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

theorem wiresLen' (G : List Gate) (x : List Bool) :
    (Circuit.wires ⟨G, 0⟩ x).length = x.length + G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton G g ih => rw [wiresSnoc', List.length_append, ih]; simp; omega

theorem wiresPre' (G G' : List Gate) (x : List Bool) :
    ∃ t, Circuit.wires ⟨G ++ G', 0⟩ x = Circuit.wires ⟨G, 0⟩ x ++ t := by
  induction G' using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton G' g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨G ++ G', 0⟩ x).getD i false)], ?_⟩
    rw [← List.append_assoc, wiresSnoc', ht, List.append_assoc]

theorem evalW_input (G : List Gate) (x : List Bool) (w : Nat) (hw : w < x.length) :
    evalW x G w = x.getD w false := by
  obtain ⟨t, ht⟩ := wiresPre' [] G x
  simp only [List.nil_append] at ht
  unfold evalW
  rw [ht]
  have hw' : w < (Circuit.wires ⟨[], 0⟩ x).length := by simpa [Circuit.wires] using hw
  rw [List.getD_append _ _ _ _ hw']
  simp [Circuit.wires]

structure Build (inputs : Nat) where
  gates : List Gate
  mono : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
  reads : ∀ j < gates.length, ∀ i ∈ (gates.getD j ⟨GateOp.or, []⟩).inputs, i < inputs + j

def Build.empty (inputs : Nat) : Build inputs :=
  ⟨[], fun _ h => by simp at h, fun _ h => by simp at h⟩

def Extends {inputs : Nat} (b1 b2 : Build inputs) : Prop :=
  ∃ t, b2.gates = b1.gates ++ t

theorem Extends.refl {inputs : Nat} (b : Build inputs) : Extends b b :=
  ⟨[], by simp⟩

theorem Extends.trans {inputs : Nat} {b1 b2 b3 : Build inputs}
    (h1 : Extends b1 b2) (h2 : Extends b2 b3) : Extends b1 b3 := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc]⟩

theorem Extends.evalW {inputs : Nat} {b1 b2 : Build inputs} (hext : Extends b1 b2)
    (x : List Bool) (hx : x.length = inputs) (w : Nat) (hw : w < inputs + b1.gates.length) :
    evalW x b2.gates w = evalW x b1.gates w := by
  obtain ⟨t, ht⟩ := hext
  obtain ⟨u, hu⟩ := wiresPre' b1.gates t x
  rw [← ht] at hu
  unfold PEqualNP.Outside.L_lib_1764_aux.evalW
  rw [hu]
  exact List.getD_append _ _ _ _ (by rw [wiresLen', hx]; exact hw)

theorem Extends.le {inputs : Nat} {b1 b2 : Build inputs} (hext : Extends b1 b2) :
    b1.gates.length ≤ b2.gates.length := by
  obtain ⟨t, ht⟩ := hext
  rw [ht, List.length_append]
  omega

def pushGate {inputs : Nat} (b : Build inputs) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (ins : List Nat) (hlen : ins.length ≤ 2) (hins : ∀ i ∈ ins, i < inputs + b.gates.length) :
    Nat × Build inputs :=
  (inputs + b.gates.length,
   ⟨b.gates ++ [⟨op, ins⟩],
    fun g hg => by
      rcases List.mem_append.1 hg with hg | hg
      · exact b.mono g hg
      · simp only [List.mem_singleton] at hg; subst hg; exact ⟨hop, hlen⟩,
    fun j hj i hi => by
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < b.gates.length
      · rw [List.getD_append _ _ _ _ hlt] at hi
        exact b.reads j hlt i hi
      · have hj' : j = b.gates.length := by omega
        subst hj'
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero] at hi
        exact hins i hi⟩)

theorem pushGate_extends {inputs : Nat} (b : Build inputs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List Nat) (hlen : ins.length ≤ 2)
    (hins : ∀ i ∈ ins, i < inputs + b.gates.length) :
    Extends b (pushGate b op hop ins hlen hins).2 :=
  ⟨[⟨op, ins⟩], rfl⟩

theorem pushGate_size {inputs : Nat} (b : Build inputs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List Nat) (hlen : ins.length ≤ 2)
    (hins : ∀ i ∈ ins, i < inputs + b.gates.length) :
    (pushGate b op hop ins hlen hins).2.gates.length = b.gates.length + 1 := by
  simp [pushGate]

theorem pushGate_bound {inputs : Nat} (b : Build inputs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List Nat) (hlen : ins.length ≤ 2)
    (hins : ∀ i ∈ ins, i < inputs + b.gates.length) :
    (pushGate b op hop ins hlen hins).1 < inputs + (pushGate b op hop ins hlen hins).2.gates.length := by
  simp [pushGate]

theorem pushGate_evalW {inputs : Nat} (b : Build inputs) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) (ins : List Nat) (hlen : ins.length ≤ 2)
    (hins : ∀ i ∈ ins, i < inputs + b.gates.length) (x : List Bool) (hx : x.length = inputs) :
    evalW x (pushGate b op hop ins hlen hins).2.gates (pushGate b op hop ins hlen hins).1 =
      op.eval (ins.map (evalW x b.gates)) := by
  simp only [pushGate, evalW, wiresSnoc']
  have hl : (Circuit.wires ⟨b.gates, 0⟩ x).length = inputs + b.gates.length := by
    rw [wiresLen', hx]
  rw [List.getD_append_right _ _ _ _ (by rw [hl]), hl, Nat.sub_self, List.getD_cons_zero]
  rfl

def pushAnd {inputs : Nat} (b : Build inputs) (u v : Nat)
    (hu : u < inputs + b.gates.length) (hv : v < inputs + b.gates.length) : Nat × Build inputs :=
  pushGate b GateOp.and (Or.inl rfl) [u, v] (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption)

theorem pushAnd_bound {inputs : Nat} (b : Build inputs) (u v : Nat)
    (hu : u < inputs + b.gates.length) (hv : v < inputs + b.gates.length) :
    (pushAnd b u v hu hv).1 < inputs + (pushAnd b u v hu hv).2.gates.length :=
  pushGate_bound _ _ _ _ _ _

def pushOr {inputs : Nat} (b : Build inputs) (u v : Nat)
    (hu : u < inputs + b.gates.length) (hv : v < inputs + b.gates.length) : Nat × Build inputs :=
  pushGate b GateOp.or (Or.inr rfl) [u, v] (by simp) (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption)

theorem pushAnd_eval {inputs : Nat} (b : Build inputs) (u v : Nat)
    (hu : u < inputs + b.gates.length) (hv : v < inputs + b.gates.length)
    (x : List Bool) (hx : x.length = inputs) :
    evalW x (pushAnd b u v hu hv).2.gates (pushAnd b u v hu hv).1 = true ↔
      evalW x b.gates u = true ∧ evalW x b.gates v = true := by
  unfold pushAnd
  rw [pushGate_evalW _ _ _ _ _ _ x hx]
  simp [GateOp.eval]

theorem pushOr_eval {inputs : Nat} (b : Build inputs) (u v : Nat)
    (hu : u < inputs + b.gates.length) (hv : v < inputs + b.gates.length)
    (x : List Bool) (hx : x.length = inputs) :
    evalW x (pushOr b u v hu hv).2.gates (pushOr b u v hu hv).1 = true ↔
      evalW x b.gates u = true ∨ evalW x b.gates v = true := by
  unfold pushOr
  rw [pushGate_evalW _ _ _ _ _ _ x hx]
  simp [GateOp.eval]

def orList {inputs : Nat} (b : Build inputs) (fW : Nat) (hfW : fW < inputs + b.gates.length) :
    (ws : List Nat) → (∀ w ∈ ws, w < inputs + b.gates.length) →
      { p : Nat × Build inputs // Extends b p.2 ∧ p.1 < inputs + p.2.gates.length }
  | [], _ => ⟨(fW, b), Extends.refl b, hfW⟩
  | [w], hws => ⟨(w, b), Extends.refl b, hws w (List.mem_cons_self ..)⟩
  | w :: w2 :: rest, hws =>
    let res := orList b fW hfW (w2 :: rest) (fun u hu => hws u (List.mem_cons_of_mem _ hu))
    let hw1 : w < inputs + res.1.2.gates.length :=
      Nat.lt_of_lt_of_le (hws w (List.mem_cons_self ..)) (Nat.add_le_add_left res.2.1.le inputs)
    ⟨pushOr res.1.2 w res.1.1 hw1 res.2.2,
      Extends.trans res.2.1 (pushGate_extends _ _ _ _ _ _),
      pushGate_bound _ _ _ _ _ _⟩
termination_by ws _ => ws.length

theorem orList_extends {inputs : Nat} (b : Build inputs) (fW : Nat) (hfW : fW < inputs + b.gates.length)
    (ws : List Nat) (hws : ∀ w ∈ ws, w < inputs + b.gates.length) :
    Extends b (orList b fW hfW ws hws).1.2 :=
  (orList b fW hfW ws hws).2.1

theorem orList_bound {inputs : Nat} (b : Build inputs) (fW : Nat) (hfW : fW < inputs + b.gates.length)
    (ws : List Nat) (hws : ∀ w ∈ ws, w < inputs + b.gates.length) :
    (orList b fW hfW ws hws).1.1 < inputs + (orList b fW hfW ws hws).1.2.gates.length :=
  (orList b fW hfW ws hws).2.2

theorem orList_size {inputs : Nat} (b : Build inputs) (fW : Nat) (hfW : fW < inputs + b.gates.length)
    (ws : List Nat) (hws : ∀ w ∈ ws, w < inputs + b.gates.length) :
    (orList b fW hfW ws hws).1.2.gates.length ≤ b.gates.length + (ws.length - 1) := by
  induction ws with
  | nil => simp [orList]
  | cons w t ih =>
    cases t with
    | nil => simp [orList]
    | cons w2 rest =>
      simp only [orList, pushOr]
      rw [pushGate_size]
      have := ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      simp only [List.length_cons] at this ⊢
      omega

theorem orList_eval {inputs : Nat} (b : Build inputs) (fW : Nat) (hfW : fW < inputs + b.gates.length)
    (ws : List Nat) (hws : ∀ w ∈ ws, w < inputs + b.gates.length)
    (x : List Bool) (hx : x.length = inputs) (hf : evalW x b.gates fW = false) :
    evalW x (orList b fW hfW ws hws).1.2.gates (orList b fW hfW ws hws).1.1 = true ↔
      ∃ w ∈ ws, evalW x b.gates w = true := by
  induction ws with
  | nil =>
    simp [orList, hf]
  | cons w t ih =>
    cases t with
    | nil =>
      simp [orList]
    | cons w2 rest =>
      simp only [orList]
      rw [pushOr_eval _ _ _ _ _ x hx]
      have hext := orList_extends b fW hfW (w2 :: rest) (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      rw [hext.evalW x hx w (hws w (List.mem_cons_self ..))]
      rw [ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))]
      simp only [List.mem_cons]
      constructor
      · rintro (hw | ⟨u, hu, hval⟩)
        · exact ⟨w, Or.inl rfl, hw⟩
        · exact ⟨u, Or.inr hu, hval⟩
      · rintro ⟨u, rfl | hu, hval⟩
        · exact Or.inl hval
        · exact Or.inr ⟨u, hu, hval⟩

def seqBuild {inputs : Nat} (m : Nat) (b : Build inputs)
    (step : (i : Nat) → i < m → (b0 : Build inputs) → Extends b b0 →
      { p : Nat × Build inputs // Extends b0 p.2 }) :
    { p : (Nat → Nat) × Build inputs // Extends b p.2 } :=
  match m with
  | 0 => ⟨(fun _ => 0, b), Extends.refl b⟩
  | m + 1 =>
    let prev := seqBuild m b (fun i hi b0 he => step i (Nat.lt_succ_of_lt hi) b0 he)
    let cur := step m (Nat.lt_succ_self m) prev.1.2 prev.2
    ⟨(fun i => if i = m then cur.1.1 else prev.1.1 i, cur.1.2), Extends.trans prev.2 cur.2⟩

theorem seqBuild_size {inputs : Nat} (m : Nat) (b : Build inputs) (B : Nat)
    (step : (i : Nat) → i < m → (b0 : Build inputs) → Extends b b0 →
      { p : Nat × Build inputs // Extends b0 p.2 })
    (hB : ∀ i hi b0 he, (step i hi b0 he).1.2.gates.length ≤ b0.gates.length + B) :
    (seqBuild m b step).1.2.gates.length ≤ b.gates.length + m * B := by
  induction m with
  | zero => simp [seqBuild]
  | succ m ih =>
    simp only [seqBuild]
    let step' := fun i hi b0 he => step i (Nat.lt_succ_of_lt hi) b0 he
    have h1 := ih step' (fun i hi b0 he => hB i (Nat.lt_succ_of_lt hi) b0 he)
    have h2 := hB m (Nat.lt_succ_self m) (seqBuild m b step').1.2 (seqBuild m b step').2
    dsimp only [step'] at h1 h2
    rw [Nat.succ_mul]
    omega

theorem seqBuild_bound {inputs : Nat} (m : Nat) (b : Build inputs)
    (step : (i : Nat) → i < m → (b0 : Build inputs) → Extends b b0 →
      { p : Nat × Build inputs // Extends b0 p.2 })
    (hb : ∀ i hi b0 he, (step i hi b0 he).1.1 < inputs + (step i hi b0 he).1.2.gates.length) :
    ∀ i < m, (seqBuild m b step).1.1 i < inputs + (seqBuild m b step).1.2.gates.length := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    simp only [seqBuild]
    by_cases him : i = m
    · rw [if_pos him]
      exact hb m (Nat.lt_succ_self m) _ _
    · rw [if_neg him]
      let step' := fun j hj b0 he => step j (Nat.lt_succ_of_lt hj) b0 he
      have h1 := ih step' (fun j hj b0 he => hb j (Nat.lt_succ_of_lt hj) b0 he) i (by omega)
      have h2 := (step m (Nat.lt_succ_self m) (seqBuild m b step').1.2 (seqBuild m b step').2).2.le
      dsimp only [step'] at h1 h2
      omega

theorem seqBuild_eval {inputs : Nat} (m : Nat) (b : Build inputs)
    (step : (i : Nat) → i < m → (b0 : Build inputs) → Extends b b0 →
      { p : Nat × Build inputs // Extends b0 p.2 })
    (x : List Bool) (hx : x.length = inputs) (P : Nat → Prop)
    (hb : ∀ i hi b0 he, (step i hi b0 he).1.1 < inputs + (step i hi b0 he).1.2.gates.length)
    (hp : ∀ i hi b0 he, evalW x (step i hi b0 he).1.2.gates (step i hi b0 he).1.1 = true ↔ P i) :
    ∀ i < m, evalW x (seqBuild m b step).1.2.gates ((seqBuild m b step).1.1 i) = true ↔ P i := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    simp only [seqBuild]
    by_cases him : i = m
    · rw [if_pos him, him]
      exact hp m (Nat.lt_succ_self m) _ _
    · rw [if_neg him]
      let step' := fun j hj b0 he => step j (Nat.lt_succ_of_lt hj) b0 he
      have hbound := seqBuild_bound m b step'
        (fun j hj b0 he => hb j (Nat.lt_succ_of_lt hj) b0 he) i (by omega)
      have hext := (step m (Nat.lt_succ_self m) (seqBuild m b step').1.2 (seqBuild m b step').2).2
      rw [hext.evalW x hx _ hbound]
      exact ih step'
        (fun j hj b0 he => hb j (Nat.lt_succ_of_lt hj) b0 he)
        (fun j hj b0 he => hp j (Nat.lt_succ_of_lt hj) b0 he) i (by omega)

end CircuitBuilder

section GridCircuit

def colStateIdx (h : Nat) (c : Fin 3) (k : Fin (h + 1)) : Nat :=
  3 * k.val + c.val

theorem colStateIdx_lt (h : Nat) (c : Fin 3) (k : Fin (h + 1)) :
    colStateIdx h c k < 3 * (h + 1) := by
  unfold colStateIdx
  omega

def fullIdx (h : Nat) (j : Nat) (c : Fin 3) (k : Fin (h + 1)) : Nat :=
  j * (3 * (h + 1)) + colStateIdx h c k

theorem fullIdx_lt (h l j : Nat) (hj : j ≤ l) (c : Fin 3) (k : Fin (h + 1)) :
    fullIdx h j c k < (l + 1) * (3 * (h + 1)) := by
  unfold fullIdx colStateIdx
  have h1 : j * (3 * (h + 1)) + (3 * k.val + c.val) < (j + 1) * (3 * (h + 1)) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj))

theorem fullIdx_div (h j : Nat) (c : Fin 3) (k : Fin (h + 1)) :
    fullIdx h j c k / (3 * (h + 1)) = j := by
  unfold fullIdx colStateIdx
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem fullIdx_mod (h j : Nat) (c : Fin 3) (k : Fin (h + 1)) :
    fullIdx h j c k % (3 * (h + 1)) = 3 * k.val + c.val := by
  unfold fullIdx colStateIdx
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

def buildLoc (h l : Nat) :
    { p : (Nat → Nat) × Build (6 * (l + 1) + 2) // Extends (Build.empty _) p.2 } :=
  seqBuild ((l + 1) * (3 * (h + 1))) (Build.empty _) (fun idx hidx b0 he =>
    let S := 3 * (h + 1)
    let j := idx / S
    let rem := idx % S
    let c := rem % 3
    let k := rem / 3
    let bc := (c + 2 * k + 2 * h) % 3
    let wA := 3 * j + c
    let wB := 3 * (l + 1) + 3 * j + bc
    have hj : j < l + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
    have hrem : rem < S := Nat.mod_lt idx (by omega)
    have hwA : wA < 6 * (l + 1) + 2 := by omega
    have hwB : wB < 6 * (l + 1) + 2 := by omega
    ⟨pushAnd b0 wA wB (lt_of_lt_of_le hwA (by omega)) (lt_of_lt_of_le hwB (by omega)),
     pushGate_extends _ _ _ _ _ _⟩)

theorem buildLoc_size (h l : Nat) :
    (buildLoc h l).1.2.gates.length ≤ 3 * ((h + 1) * (l + 1)) := by
  have hsz : (buildLoc h l).1.2.gates.length ≤
      (Build.empty (6 * (l + 1) + 2)).gates.length + ((l + 1) * (3 * (h + 1))) * 1 := by
    refine seqBuild_size ((l + 1) * (3 * (h + 1))) (Build.empty _) 1 _ (fun _ _ b0 _ => ?_)
    dsimp only
    unfold pushAnd
    rw [pushGate_size]
  simp only [Build.empty, List.length_nil, Nat.zero_add, Nat.mul_one] at hsz
  exact le_trans hsz (by rw [Nat.mul_comm (l + 1) (3 * (h + 1)), Nat.mul_assoc])

theorem buildLoc_bound (h l : Nat) :
    ∀ idx < (l + 1) * (3 * (h + 1)),
      (buildLoc h l).1.1 idx < 6 * (l + 1) + 2 + (buildLoc h l).1.2.gates.length := by
  refine seqBuild_bound _ _ _ (fun _ _ _ _ => by dsimp only; exact pushGate_bound _ _ _ _ _ _)

theorem buildLoc_eval (h l : Nat) (A B : Fin (l + 1) → Fin 3 → Bool) :
    let x := (List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten ++
      (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j))).flatten ++ [false, true]
    ∀ (j : Fin (l + 1)) (c : Fin 3) (k : Fin (h + 1)),
      evalW x (buildLoc h l).1.2.gates ((buildLoc h l).1.1 (fullIdx h j.val c k)) = true ↔
        A j c = true ∧ B j (bCol h c k) = true := by
  intro x j c k
  let P : Nat → Prop := fun idx =>
    let S := 3 * (h + 1)
    let jv := idx / S
    let rem := idx % S
    let cv := rem % 3
    let kv := rem / 3
    if hj : jv < l + 1 then
      A ⟨jv, hj⟩ ⟨cv, by omega⟩ = true ∧ B ⟨jv, hj⟩ (bCol h ⟨cv, by omega⟩ ⟨kv, by
        have : rem < S := Nat.mod_lt idx (by omega); omega⟩) = true
    else False
  have hx : x.length = 6 * (l + 1) + 2 := input_len A B
  have hspec : evalW x (buildLoc h l).1.2.gates ((buildLoc h l).1.1 (fullIdx h j.val c k)) = true ↔
      P (fullIdx h j.val c k) := by
    refine seqBuild_eval ((l + 1) * (3 * (h + 1))) (Build.empty _) _ x hx P
      (fun _ _ _ _ => by dsimp only; exact pushGate_bound _ _ _ _ _ _)
      (fun idx hidx b0 he => ?_)
      (fullIdx h j.val c k) (fullIdx_lt h l j.val (by omega) c k)
    dsimp only
    rw [pushAnd_eval _ _ _ _ _ x hx]
    have hj : idx / (3 * (h + 1)) < l + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
    have hrem : idx % (3 * (h + 1)) < 3 * (h + 1) := Nat.mod_lt idx (by omega)
    have hwA : 3 * (idx / (3 * (h + 1))) + idx % (3 * (h + 1)) % 3 < x.length := by rw [hx]; omega
    have hwB : 3 * (l + 1) + 3 * (idx / (3 * (h + 1))) + (idx % (3 * (h + 1)) % 3 + 2 * (idx % (3 * (h + 1)) / 3) + 2 * h) % 3 < x.length := by
      rw [hx]; omega
    rw [evalW_input _ _ _ hwA, evalW_input _ _ _ hwB]
    have hiA := input_A A B ⟨idx / (3 * (h + 1)), hj⟩ ⟨idx % (3 * (h + 1)) % 3, by omega⟩
    have hiB := input_B A B ⟨idx / (3 * (h + 1)), hj⟩
      (bCol h ⟨idx % (3 * (h + 1)) % 3, by omega⟩ ⟨idx % (3 * (h + 1)) / 3, by omega⟩)
    dsimp only [bCol] at hiB
    dsimp only [P]
    rw [dif_pos hj]
    rw [hiA, hiB]
    dsimp only [bCol]
    exact Iff.rfl
  rw [hspec]
  dsimp only [P]
  simp only [fullIdx_div, fullIdx_mod, dif_pos j.isLt]
  have hcm : (3 * k.val + c.val) % 3 = c.val := by omega
  have hkd : (3 * k.val + c.val) / 3 = k.val := by omega
  simp only [hcm, hkd, Fin.eta]

def colStepList {_inputs : Nat} (h : Nat) (prev : Nat → Nat) (c : Fin 3) (k : Fin (h + 1))
    (isFwd : Bool) : List Nat :=
  if isFwd then
    let c1 : Fin 3 := ⟨(c.val + 2) % 3, by omega⟩
    let c2 : Fin 3 := ⟨(c.val + 1) % 3, by omega⟩
    [prev (colStateIdx h c1 k), prev (colStateIdx h c2 k)] ++
      (if hk1 : k.val + 1 ≤ h then [prev (colStateIdx h c1 ⟨k.val + 1, by omega⟩)] else []) ++
      (if hk0 : 0 < k.val then [prev (colStateIdx h c2 ⟨k.val - 1, by omega⟩)] else [])
  else
    let c1 : Fin 3 := ⟨(c.val + 1) % 3, by omega⟩
    let c2 : Fin 3 := ⟨(c.val + 2) % 3, by omega⟩
    [prev (colStateIdx h c1 k), prev (colStateIdx h c2 k)] ++
      (if hk0 : 0 < k.val then [prev (colStateIdx h c1 ⟨k.val - 1, by omega⟩)] else []) ++
      (if hk1 : k.val + 1 ≤ h then [prev (colStateIdx h c2 ⟨k.val + 1, by omega⟩)] else [])

theorem colStepList_len {inputs : Nat} (h : Nat) (prev : Nat → Nat) (c : Fin 3) (k : Fin (h + 1))
    (isFwd : Bool) :
    (colStepList (_inputs := inputs) h prev c k isFwd).length ≤ 4 := by
  unfold colStepList
  split_ifs <;> simp

theorem colStepList_bound {inputs : Nat} (h : Nat) (prev : Nat → Nat) (c : Fin 3) (k : Fin (h + 1))
    (isFwd : Bool) (lim : Nat) (hprev : ∀ idx < 3 * (h + 1), prev idx < lim) :
    ∀ w ∈ colStepList (_inputs := inputs) h prev c k isFwd, w < lim := by
  intro w hw
  cases isFwd <;>
    simp only [colStepList, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
  · rcases hw with ((rfl | rfl) | hw) | hw
    · exact hprev _ (colStateIdx_lt h _ _)
    · exact hprev _ (colStateIdx_lt h _ _)
    · split_ifs at hw <;> simp at hw; subst hw; exact hprev _ (colStateIdx_lt h _ _)
    · split_ifs at hw <;> simp at hw; subst hw; exact hprev _ (colStateIdx_lt h _ _)
  · rcases hw with ((rfl | rfl) | hw) | hw
    · exact hprev _ (colStateIdx_lt h _ _)
    · exact hprev _ (colStateIdx_lt h _ _)
    · split_ifs at hw <;> simp at hw; subst hw; exact hprev _ (colStateIdx_lt h _ _)
    · split_ifs at hw <;> simp at hw; subst hw; exact hprev _ (colStateIdx_lt h _ _)

theorem mem_colStepList_fwd {inputs : Nat} (h : Nat) (prev : Nat → Nat) (c : Fin 3) (k : Fin (h + 1))
    (valOf : Nat → Bool) :
    (∃ w ∈ colStepList (_inputs := inputs) h prev c k true, valOf w = true) ↔
      ∃ c' k', trans h c' k' c k ∧ valOf (prev (colStateIdx h c' k')) = true := by
  unfold colStepList
  simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨w, hw, hv⟩
    rcases hw with ((rfl | rfl) | hw) | hw
    · refine ⟨⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, k,
        Or.inl ⟨by simp only [Fin.val_mk]; omega, Or.inl rfl⟩, hv⟩
    · refine ⟨⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, k,
        Or.inr ⟨by simp only [Fin.val_mk]; omega, Or.inl rfl⟩, hv⟩
    · split_ifs at hw with hk1
      · simp only [List.mem_singleton] at hw; subst hw
        refine ⟨⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val + 1, by omega⟩,
          Or.inl ⟨by simp only [Fin.val_mk]; omega, Or.inr rfl⟩, hv⟩
      · simp at hw
    · split_ifs at hw with hk0
      · simp only [List.mem_singleton] at hw; subst hw
        refine ⟨⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val - 1, by omega⟩,
          Or.inr ⟨by simp only [Fin.val_mk]; omega, Or.inr (by simp only [Fin.val_mk]; omega)⟩, hv⟩
      · simp at hw
  · rintro ⟨c', k', ht, hv⟩
    rcases ht with ⟨hc, hk | hk⟩ | ⟨hc, hk | hk⟩
    · have hc' : c' = ⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; omega)
      have hk' : k' = k := Fin.ext hk.symm
      rw [hc', hk'] at hv
      exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), hv⟩
    · have hc' : c' = ⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; omega)
      have hk1 : k.val + 1 ≤ h := by omega
      have hk' : k' = ⟨k.val + 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [hc', hk'] at hv
      exact ⟨_, Or.inl (Or.inr (by rw [dif_pos hk1]; exact List.mem_singleton_self _)), hv⟩
    · have hc' : c' = ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; omega)
      have hk' : k' = k := Fin.ext hk.symm
      rw [hc', hk'] at hv
      exact ⟨_, Or.inl (Or.inl (Or.inr rfl)), hv⟩
    · have hc' : c' = ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ :=
        Fin.ext (by simp only [Fin.val_mk]; omega)
      have hk0 : 0 < k.val := by omega
      have hk' : k' = ⟨k.val - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [hc', hk'] at hv
      exact ⟨_, Or.inr (by rw [dif_pos hk0]; exact List.mem_singleton_self _), hv⟩

theorem mem_colStepList_bwd {inputs : Nat} (h : Nat) (prev : Nat → Nat) (c : Fin 3) (k : Fin (h + 1))
    (valOf : Nat → Bool) :
    (∃ w ∈ colStepList (_inputs := inputs) h prev c k false, valOf w = true) ↔
      ∃ c' k', trans h c k c' k' ∧ valOf (prev (colStateIdx h c' k')) = true := by
  unfold colStepList
  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨w, hw, hv⟩
    rcases hw with ((rfl | rfl) | hw) | hw
    · refine ⟨⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, k, Or.inl ⟨rfl, Or.inl rfl⟩, hv⟩
    · refine ⟨⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, k, Or.inr ⟨rfl, Or.inl rfl⟩, hv⟩
    · split_ifs at hw with hk0
      · simp only [List.mem_singleton] at hw; subst hw
        refine ⟨⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val - 1, by omega⟩,
          Or.inl ⟨rfl, Or.inr (by simp only [Fin.val_mk]; omega)⟩, hv⟩
      · simp at hw
    · split_ifs at hw with hk1
      · simp only [List.mem_singleton] at hw; subst hw
        refine ⟨⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, ⟨k.val + 1, by omega⟩,
          Or.inr ⟨rfl, Or.inr rfl⟩, hv⟩
      · simp at hw
  · rintro ⟨c', k', ht, hv⟩
    rcases ht with ⟨hc, hk | hk⟩ | ⟨hc, hk | hk⟩
    · have hc' : c' = ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc
      have hk' : k' = k := Fin.ext hk
      rw [hc', hk'] at hv
      exact ⟨_, Or.inl (Or.inl (Or.inl rfl)), hv⟩
    · have hc' : c' = ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc
      have hk0 : 0 < k.val := by omega
      have hk' : k' = ⟨k.val - 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [hc', hk'] at hv
      exact ⟨_, Or.inl (Or.inr (by rw [dif_pos hk0]; exact List.mem_singleton_self _)), hv⟩
    · have hc' : c' = ⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc
      have hk' : k' = k := Fin.ext hk
      rw [hc', hk'] at hv
      exact ⟨_, Or.inl (Or.inl (Or.inr rfl)), hv⟩
    · have hc' : c' = ⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ := Fin.ext hc
      have hk1 : k.val + 1 ≤ h := by omega
      have hk' : k' = ⟨k.val + 1, by omega⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
      rw [hc', hk'] at hv
      exact ⟨_, Or.inr (by rw [dif_pos hk1]; exact List.mem_singleton_self _), hv⟩

def buildFwd (h l : Nat) (loc : Nat → Nat) (bLoc : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bLoc.gates.length) :
    (j : Nat) → j ≤ l →
      { p : (Nat → Nat) × Build (6 * (l + 1) + 2) //
        Extends bLoc p.2 ∧ ∀ rem < 3 * (h + 1), p.1 rem < 6 * (l + 1) + 2 + p.2.gates.length }
  | 0, _ =>
    ⟨(fun rem => if hrem : rem < 3 * (h + 1) then
        loc (fullIdx h 0 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩) else 0, bLoc),
      Extends.refl bLoc, fun rem hrem => by
        dsimp only; rw [dif_pos hrem]; exact hloc _ (fullIdx_lt h l 0 (Nat.zero_le l) _ _)⟩
  | j + 1, hj =>
    let prev := buildFwd h l loc bLoc hloc j (by omega)
    let res := seqBuild (3 * (h + 1)) prev.1.2 (fun rem hrem b0 he =>
      let c : Fin 3 := ⟨rem % 3, by omega⟩
      let k : Fin (h + 1) := ⟨rem / 3, by omega⟩
      let ws := colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 c k true
      have hprevB : ∀ idx < 3 * (h + 1), prev.1.1 idx < 6 * (l + 1) + 2 + b0.gates.length :=
        fun idx hidx => lt_of_lt_of_le (prev.2.2 idx hidx) (Nat.add_le_add_left he.le _)
      have hws : ∀ w ∈ ws, w < 6 * (l + 1) + 2 + b0.gates.length :=
        colStepList_bound h prev.1.1 c k true _ hprevB
      have hfW : 6 * (l + 1) < 6 * (l + 1) + 2 + b0.gates.length := by omega
      let orRes := orList b0 (6 * (l + 1)) hfW ws hws
      have hlocB : loc (fullIdx h (j + 1) c k) < 6 * (l + 1) + 2 + orRes.1.2.gates.length :=
        lt_of_lt_of_le (hloc _ (fullIdx_lt h l (j + 1) hj c k))
          (Nat.add_le_add_left (Extends.trans prev.2.1 (Extends.trans he orRes.2.1)).le _)
      let andRes := pushAnd orRes.1.2 orRes.1.1 (loc (fullIdx h (j + 1) c k)) orRes.2.2 hlocB
      ⟨andRes, Extends.trans orRes.2.1 (pushGate_extends _ _ _ _ _ _)⟩)
    ⟨res.1, Extends.trans prev.2.1 res.2, by
      dsimp only [res]
      exact seqBuild_bound _ _ _ (fun _ _ _ _ => by dsimp only; exact pushAnd_bound _ _ _ _ _)⟩

theorem buildFwd_bound (h l : Nat) (loc : Nat → Nat) (bLoc : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bLoc.gates.length)
    (j : Nat) (hj : j ≤ l) :
    ∀ rem < 3 * (h + 1), (buildFwd h l loc bLoc hloc j hj).1.1 rem <
      6 * (l + 1) + 2 + (buildFwd h l loc bLoc hloc j hj).1.2.gates.length :=
  (buildFwd h l loc bLoc hloc j hj).2.2

theorem buildFwd_size (h l : Nat) (loc : Nat → Nat) (bLoc : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bLoc.gates.length)
    (j : Nat) (hj : j ≤ l) :
    (buildFwd h l loc bLoc hloc j hj).1.2.gates.length ≤
      bLoc.gates.length + j * (4 * (3 * (h + 1))) := by
  induction j with
  | zero => simp [buildFwd]
  | succ j ih =>
    have hprev := ih (by omega)
    have hstep : (buildFwd h l loc bLoc hloc (j + 1) hj).1.2.gates.length ≤
        (buildFwd h l loc bLoc hloc j (by omega)).1.2.gates.length + (3 * (h + 1)) * (4 * 1) := by
      simp only [buildFwd]
      refine seqBuild_size (3 * (h + 1)) _ (4 * 1) _ (fun rem hrem b0 he => ?_)
      dsimp only
      unfold pushAnd
      rw [pushGate_size]
      have hor := orList_size b0 (6 * (l + 1)) (by omega)
        (colStepList (_inputs := 6 * (l + 1) + 2) h (buildFwd h l loc bLoc hloc j (by omega)).1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ true) (by
          intro w hw
          exact colStepList_bound h (buildFwd h l loc bLoc hloc j (by omega)).1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ true _ (fun idx hidx =>
            lt_of_lt_of_le (buildFwd_bound h l loc bLoc hloc j (by omega) idx hidx)
              (Nat.add_le_add_left he.le _)) w hw)
      have hlen := colStepList_len (inputs := 6 * (l + 1) + 2) h
        (buildFwd h l loc bLoc hloc j (by omega)).1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ true
      omega
    rw [Nat.succ_mul j]
    omega

def HasFwdPath {h : Nat} (locOK : Nat → Fin 3 → Fin (h + 1) → Prop)
    (j : Nat) (c : Fin 3) (k : Fin (h + 1)) : Prop :=
  ∃ p : Fin (j + 1) → Fin 3 × Fin (h + 1),
    p ⟨j, Nat.lt_succ_self j⟩ = (c, k) ∧
    (∀ t : Fin (j + 1), locOK t.val (p t).1 (p t).2) ∧
    ∀ t (ht : t + 1 ≤ j),
      trans h (p ⟨t, by omega⟩).1 (p ⟨t, by omega⟩).2 (p ⟨t + 1, by omega⟩).1 (p ⟨t + 1, by omega⟩).2

theorem buildFwd_eval (h l : Nat) (loc : Nat → Nat) (bLoc : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bLoc.gates.length)
    (x : List Bool) (hx : x.length = 6 * (l + 1) + 2)
    (hxf : evalW x bLoc.gates (6 * (l + 1)) = false)
    (locOK : Nat → Fin 3 → Fin (h + 1) → Prop)
    (hlocE : ∀ j (hj : j ≤ l) c k, evalW x bLoc.gates (loc (fullIdx h j c k)) = true ↔ locOK j c k)
    (j : Nat) (hj : j ≤ l) :
    ∀ c k, evalW x (buildFwd h l loc bLoc hloc j hj).1.2.gates
        ((buildFwd h l loc bLoc hloc j hj).1.1 (colStateIdx h c k)) = true ↔
      HasFwdPath locOK j c k := by
  induction j with
  | zero =>
    intro c k
    simp only [buildFwd, colStateIdx]
    rw [dif_pos (by omega)]
    have hcm : (3 * k.val + c.val) % 3 = c.val := by omega
    have hkd : (3 * k.val + c.val) / 3 = k.val := by omega
    simp only [hcm, hkd, Fin.eta]
    rw [hlocE 0 hj c k]
    constructor
    · intro hok
      refine ⟨fun _ => (c, k), rfl, fun t => ?_, fun t ht => by omega⟩
      have : t.val = 0 := by omega
      rw [this]
      exact hok
    · rintro ⟨p, hp0, hpok, _⟩
      have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
      rw [h0] at hp0
      have := hpok 0
      simpa [hp0] using this
  | succ j ih =>
    intro c k
    let prev := buildFwd h l loc bLoc hloc j (by omega)
    let P : Nat → Prop := fun rem =>
      if hrem : rem < 3 * (h + 1) then
        HasFwdPath locOK (j + 1) ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩
      else False
    have hspec : evalW x (buildFwd h l loc bLoc hloc (j + 1) hj).1.2.gates
          ((buildFwd h l loc bLoc hloc (j + 1) hj).1.1 (colStateIdx h c k)) = true ↔
        P (colStateIdx h c k) := by
      simp only [buildFwd]
      refine seqBuild_eval (3 * (h + 1)) prev.1.2 _ x hx P
        (fun _ _ _ _ => by dsimp only; exact pushAnd_bound _ _ _ _ _)
        (fun rem hrem b0 he => ?_)
        (colStateIdx h c k) (colStateIdx_lt h c k)
      dsimp only
      rw [pushAnd_eval _ _ _ _ _ x hx]
      have hext1 := orList_extends b0 (6 * (l + 1)) (by omega)
        (colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ true)
        (fun w hw => colStepList_bound h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ true _
          (fun idx hidx => lt_of_lt_of_le (buildFwd_bound h l loc bLoc hloc j (by omega) idx hidx)
            (Nat.add_le_add_left he.le _)) w hw)
      have hlocB : loc (fullIdx h (j + 1) ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩) <
          6 * (l + 1) + 2 + b0.gates.length :=
        lt_of_lt_of_le (hloc _ (fullIdx_lt h l (j + 1) hj _ _))
          (Nat.add_le_add_left (Extends.trans prev.2.1 he).le _)
      rw [hext1.evalW x hx _ hlocB]
      rw [(Extends.trans prev.2.1 he).evalW x hx _ (hloc _ (fullIdx_lt h l (j + 1) hj _ _))]
      rw [hlocE (j + 1) hj _ _]
      have hf0 : evalW x b0.gates (6 * (l + 1)) = false := by
        rw [(Extends.trans prev.2.1 he).evalW x hx _ (by omega)]
        exact hxf
      rw [orList_eval b0 (6 * (l + 1)) (by omega) _ _ x hx hf0]
      have hprevAll : ∀ w ∈ colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ true,
          evalW x b0.gates w = evalW x prev.1.2.gates w := by
        intro w hw
        refine he.evalW x hx w (colStepList_bound h prev.1.1 _ _ true _
          (buildFwd_bound h l loc bLoc hloc j (by omega)) w hw)
      have hmem : (∃ w ∈ colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ true,
          evalW x b0.gates w = true) ↔
          ∃ c' k', trans h c' k' ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ ∧
            HasFwdPath locOK j c' k' := by
        have hsub : (∃ w ∈ colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ true,
            evalW x b0.gates w = true) ↔
            (∃ w ∈ colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ true,
            evalW x prev.1.2.gates w = true) := by
          constructor <;> rintro ⟨w, hw, hv⟩
          · exact ⟨w, hw, (hprevAll w hw) ▸ hv⟩
          · exact ⟨w, hw, (hprevAll w hw).symm ▸ hv⟩
        rw [hsub, mem_colStepList_fwd]
        constructor <;> rintro ⟨c', k', ht, hv⟩
        · exact ⟨c', k', ht, (ih (by omega) c' k').1 hv⟩
        · exact ⟨c', k', ht, (ih (by omega) c' k').2 hv⟩
      rw [hmem]
      dsimp only [P]
      rw [dif_pos hrem]
      constructor
      · rintro ⟨⟨c', k', ht, ⟨p, hpend, hpok, hptr⟩⟩, hok⟩
        let p' : Fin (j + 2) → Fin 3 × Fin (h + 1) := fun t =>
          if ht' : t.val ≤ j then p ⟨t.val, by omega⟩ else (⟨rem % 3, by omega⟩, ⟨rem / 3, by omega⟩)
        refine ⟨p', ?_, ?_, ?_⟩
        · dsimp only [p']
          rw [dif_neg (by omega)]
        · intro t
          by_cases ht' : t.val ≤ j
          · simp only [p', dif_pos ht']; exact hpok ⟨t.val, by omega⟩
          · simp only [p', dif_neg ht']
            have : t.val = j + 1 := by omega
            rw [this]; exact hok
        · intro t htt
          by_cases htt' : t + 1 ≤ j
          · simp only [p', dif_pos (Nat.le_of_succ_le htt'), dif_pos htt']
            exact hptr t htt'
          · have heq : t = j := by omega
            subst heq
            simp only [p', dif_pos le_rfl, dif_neg (by omega), hpend]
            exact ht
      · rintro ⟨p', hp'end, hp'ok, hp'tr⟩
        refine ⟨⟨(p' ⟨j, by omega⟩).1, (p' ⟨j, by omega⟩).2, ?_, ?_⟩, ?_⟩
        · have := hp'tr j le_rfl
          rw [hp'end] at this
          exact this
        · refine ⟨fun t => p' ⟨t.val, by omega⟩, rfl, fun t => hp'ok ⟨t.val, by omega⟩, fun t htt => hp'tr t (by omega)⟩
        · have := hp'ok ⟨j + 1, Nat.lt_succ_self _⟩
          rw [hp'end] at this
          exact this
    rw [hspec]
    dsimp only [P]
    rw [dif_pos (colStateIdx_lt h c k)]
    simp only [colStateIdx]
    have hcm : (3 * k.val + c.val) % 3 = c.val := by omega
    have hkd : (3 * k.val + c.val) / 3 = k.val := by omega
    simp only [hcm, hkd, Fin.eta]

def buildBwd (h l : Nat) (loc : Nat → Nat) (bBase : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bBase.gates.length) :
    (d : Nat) → d ≤ l →
      { p : (Nat → Nat) × Build (6 * (l + 1) + 2) //
        Extends bBase p.2 ∧ ∀ rem < 3 * (h + 1), p.1 rem < 6 * (l + 1) + 2 + p.2.gates.length }
  | 0, _ =>
    ⟨(fun rem => if hrem : rem < 3 * (h + 1) then
        loc (fullIdx h l ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩) else 0, bBase),
      Extends.refl bBase, fun rem hrem => by
        dsimp only; rw [dif_pos hrem]; exact hloc _ (fullIdx_lt h l l le_rfl _ _)⟩
  | d + 1, hd =>
    let prev := buildBwd h l loc bBase hloc d (by omega)
    let res := seqBuild (3 * (h + 1)) prev.1.2 (fun rem hrem b0 he =>
      let c : Fin 3 := ⟨rem % 3, by omega⟩
      let k : Fin (h + 1) := ⟨rem / 3, by omega⟩
      let ws := colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 c k false
      have hprevB : ∀ idx < 3 * (h + 1), prev.1.1 idx < 6 * (l + 1) + 2 + b0.gates.length :=
        fun idx hidx => lt_of_lt_of_le (prev.2.2 idx hidx) (Nat.add_le_add_left he.le _)
      have hws : ∀ w ∈ ws, w < 6 * (l + 1) + 2 + b0.gates.length :=
        colStepList_bound h prev.1.1 c k false _ hprevB
      have hfW : 6 * (l + 1) < 6 * (l + 1) + 2 + b0.gates.length := by omega
      let orRes := orList b0 (6 * (l + 1)) hfW ws hws
      have hlocB : loc (fullIdx h (l - (d + 1)) c k) < 6 * (l + 1) + 2 + orRes.1.2.gates.length :=
        lt_of_lt_of_le (hloc _ (fullIdx_lt h l (l - (d + 1)) (by omega) c k))
          (Nat.add_le_add_left (Extends.trans prev.2.1 (Extends.trans he orRes.2.1)).le _)
      let andRes := pushAnd orRes.1.2 orRes.1.1 (loc (fullIdx h (l - (d + 1)) c k)) orRes.2.2 hlocB
      ⟨andRes, Extends.trans orRes.2.1 (pushGate_extends _ _ _ _ _ _)⟩)
    ⟨res.1, Extends.trans prev.2.1 res.2, by
      dsimp only [res]
      exact seqBuild_bound _ _ _ (fun _ _ _ _ => by dsimp only; exact pushAnd_bound _ _ _ _ _)⟩

theorem buildBwd_bound (h l : Nat) (loc : Nat → Nat) (bBase : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bBase.gates.length)
    (d : Nat) (hd : d ≤ l) :
    ∀ rem < 3 * (h + 1), (buildBwd h l loc bBase hloc d hd).1.1 rem <
      6 * (l + 1) + 2 + (buildBwd h l loc bBase hloc d hd).1.2.gates.length :=
  (buildBwd h l loc bBase hloc d hd).2.2

theorem buildBwd_size (h l : Nat) (loc : Nat → Nat) (bBase : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bBase.gates.length)
    (d : Nat) (hd : d ≤ l) :
    (buildBwd h l loc bBase hloc d hd).1.2.gates.length ≤
      bBase.gates.length + d * (4 * (3 * (h + 1))) := by
  induction d with
  | zero => simp [buildBwd]
  | succ d ih =>
    have hprev := ih (by omega)
    have hstep : (buildBwd h l loc bBase hloc (d + 1) hd).1.2.gates.length ≤
        (buildBwd h l loc bBase hloc d (by omega)).1.2.gates.length + (3 * (h + 1)) * (4 * 1) := by
      simp only [buildBwd]
      refine seqBuild_size (3 * (h + 1)) _ (4 * 1) _ (fun rem hrem b0 he => ?_)
      dsimp only
      unfold pushAnd
      rw [pushGate_size]
      have hor := orList_size b0 (6 * (l + 1)) (by omega)
        (colStepList (_inputs := 6 * (l + 1) + 2) h (buildBwd h l loc bBase hloc d (by omega)).1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ false) (by
          intro w hw
          exact colStepList_bound h (buildBwd h l loc bBase hloc d (by omega)).1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ false _ (fun idx hidx =>
            lt_of_lt_of_le (buildBwd_bound h l loc bBase hloc d (by omega) idx hidx)
              (Nat.add_le_add_left he.le _)) w hw)
      have hlen := colStepList_len (inputs := 6 * (l + 1) + 2) h
        (buildBwd h l loc bBase hloc d (by omega)).1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ false
      omega
    rw [Nat.succ_mul d]
    omega

def HasBwdPath {h l : Nat} (locOK : Nat → Fin 3 → Fin (h + 1) → Prop)
    (d : Nat) (c : Fin 3) (k : Fin (h + 1)) : Prop :=
  ∃ q : Fin (d + 1) → Fin 3 × Fin (h + 1),
    q 0 = (c, k) ∧
    (∀ t : Fin (d + 1), locOK (l - d + t.val) (q t).1 (q t).2) ∧
    ∀ t (ht : t + 1 ≤ d),
      trans h (q ⟨t, by omega⟩).1 (q ⟨t, by omega⟩).2 (q ⟨t + 1, by omega⟩).1 (q ⟨t + 1, by omega⟩).2

theorem buildBwd_eval (h l : Nat) (loc : Nat → Nat) (bBase : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bBase.gates.length)
    (x : List Bool) (hx : x.length = 6 * (l + 1) + 2)
    (hxf : evalW x bBase.gates (6 * (l + 1)) = false)
    (locOK : Nat → Fin 3 → Fin (h + 1) → Prop)
    (hlocE : ∀ j (hj : j ≤ l) c k, evalW x bBase.gates (loc (fullIdx h j c k)) = true ↔ locOK j c k)
    (d : Nat) (hd : d ≤ l) :
    ∀ c k, evalW x (buildBwd h l loc bBase hloc d hd).1.2.gates
        ((buildBwd h l loc bBase hloc d hd).1.1 (colStateIdx h c k)) = true ↔
      HasBwdPath (l := l) locOK d c k := by
  induction d with
  | zero =>
    intro c k
    simp only [buildBwd, colStateIdx]
    rw [dif_pos (by omega)]
    have hcm : (3 * k.val + c.val) % 3 = c.val := by omega
    have hkd : (3 * k.val + c.val) / 3 = k.val := by omega
    simp only [hcm, hkd, Fin.eta]
    rw [hlocE l le_rfl c k]
    constructor
    · intro hok
      refine ⟨fun _ => (c, k), rfl, fun t => ?_, fun t ht => by omega⟩
      have : t.val = 0 := by omega
      simp [this, hok]
    · rintro ⟨q, hq0, hqok, _⟩
      have := hqok 0
      simpa [hq0] using this
  | succ d ih =>
    intro c k
    let prev := buildBwd h l loc bBase hloc d (by omega)
    let P : Nat → Prop := fun rem =>
      if hrem : rem < 3 * (h + 1) then
        HasBwdPath (l := l) locOK (d + 1) ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩
      else False
    have hspec : evalW x (buildBwd h l loc bBase hloc (d + 1) hd).1.2.gates
          ((buildBwd h l loc bBase hloc (d + 1) hd).1.1 (colStateIdx h c k)) = true ↔
        P (colStateIdx h c k) := by
      simp only [buildBwd]
      refine seqBuild_eval (3 * (h + 1)) prev.1.2 _ x hx P
        (fun _ _ _ _ => by dsimp only; exact pushAnd_bound _ _ _ _ _)
        (fun rem hrem b0 he => ?_)
        (colStateIdx h c k) (colStateIdx_lt h c k)
      dsimp only
      rw [pushAnd_eval _ _ _ _ _ x hx]
      have hext1 := orList_extends b0 (6 * (l + 1)) (by omega)
        (colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ false)
        (fun w hw => colStepList_bound h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ false _
          (fun idx hidx => lt_of_lt_of_le (buildBwd_bound h l loc bBase hloc d (by omega) idx hidx)
            (Nat.add_le_add_left he.le _)) w hw)
      have hlocB : loc (fullIdx h (l - (d + 1)) ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩) <
          6 * (l + 1) + 2 + b0.gates.length :=
        lt_of_lt_of_le (hloc _ (fullIdx_lt h l (l - (d + 1)) (by omega) _ _))
          (Nat.add_le_add_left (Extends.trans prev.2.1 he).le _)
      rw [hext1.evalW x hx _ hlocB]
      rw [(Extends.trans prev.2.1 he).evalW x hx _ (hloc _ (fullIdx_lt h l (l - (d + 1)) (by omega) _ _))]
      rw [hlocE (l - (d + 1)) (by omega) _ _]
      have hf0 : evalW x b0.gates (6 * (l + 1)) = false := by
        rw [(Extends.trans prev.2.1 he).evalW x hx _ (by omega)]
        exact hxf
      rw [orList_eval b0 (6 * (l + 1)) (by omega) _ _ x hx hf0]
      have hprevAll : ∀ w ∈ colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ false,
          evalW x b0.gates w = evalW x prev.1.2.gates w := by
        intro w hw
        refine he.evalW x hx w (colStepList_bound h prev.1.1 _ _ false _
          (buildBwd_bound h l loc bBase hloc d (by omega)) w hw)
      have hmem : (∃ w ∈ colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ false,
          evalW x b0.gates w = true) ↔
          ∃ c' k', trans h ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ c' k' ∧
            HasBwdPath (l := l) locOK d c' k' := by
        have hsub : (∃ w ∈ colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ false,
            evalW x b0.gates w = true) ↔
            (∃ w ∈ colStepList (_inputs := 6 * (l + 1) + 2) h prev.1.1 ⟨rem % 3, by omega⟩ ⟨rem / 3, by omega⟩ false,
            evalW x prev.1.2.gates w = true) := by
          constructor <;> rintro ⟨w, hw, hv⟩
          · exact ⟨w, hw, (hprevAll w hw) ▸ hv⟩
          · exact ⟨w, hw, (hprevAll w hw).symm ▸ hv⟩
        rw [hsub, mem_colStepList_bwd]
        constructor <;> rintro ⟨c', k', ht, hv⟩
        · exact ⟨c', k', ht, (ih (by omega) c' k').1 hv⟩
        · exact ⟨c', k', ht, (ih (by omega) c' k').2 hv⟩
      rw [hmem]
      dsimp only [P]
      rw [dif_pos hrem]
      constructor
      · rintro ⟨⟨c', k', ht, ⟨q, hq0, hqok, hqtr⟩⟩, hok⟩
        let q' : Fin (d + 2) → Fin 3 × Fin (h + 1) := fun t =>
          if ht' : t.val = 0 then (⟨rem % 3, by omega⟩, ⟨rem / 3, by omega⟩) else q ⟨t.val - 1, by omega⟩
        refine ⟨q', ?_, ?_, ?_⟩
        · simp only [q', Fin.val_zero, ↓reduceDIte]
        · intro t
          by_cases ht' : t.val = 0
          · simp only [q', dif_pos ht', ht', Nat.add_zero]; exact hok
          · simp only [q', dif_neg ht']
            have hidx : l - (d + 1) + t.val = l - d + (t.val - 1) := by omega
            rw [hidx]; exact hqok ⟨t.val - 1, by omega⟩
        · intro t htt
          by_cases ht' : t = 0
          · subst ht'
            simp only [q', dif_pos rfl, dif_neg (by omega : 0 + 1 ≠ 0), Nat.add_sub_cancel]
            have h0 : (⟨0, by omega⟩ : Fin (d + 1)) = 0 := rfl
            rw [h0, hq0]
            exact ht
          · simp only [q', dif_neg ht', dif_neg (by omega : t + 1 ≠ 0), Nat.add_sub_cancel]
            have hsub : t - 1 + 1 = t := by omega
            have htr := hqtr (t - 1) (by omega)
            simpa [hsub] using htr
      · rintro ⟨q', hq'0, hq'ok, hq'tr⟩
        refine ⟨⟨(q' ⟨1, by omega⟩).1, (q' ⟨1, by omega⟩).2, ?_, ?_⟩, ?_⟩
        · have := hq'tr 0 (by omega)
          have h0 : (⟨0, by omega⟩ : Fin (d + 2)) = 0 := rfl
          rw [h0, hq'0] at this
          exact this
        · refine ⟨fun t => q' ⟨t.val + 1, by omega⟩, rfl, fun t => ?_, fun t htt => ?_⟩
          · have hidx : l - d + t.val = l - (d + 1) + (t.val + 1) := by omega
            rw [hidx]; exact hq'ok ⟨t.val + 1, by omega⟩
          · exact hq'tr (t + 1) (by omega)
        · have := hq'ok 0
          rw [hq'0] at this
          simpa using this
    rw [hspec]
    dsimp only [P]
    rw [dif_pos (colStateIdx_lt h c k)]
    simp only [colStateIdx]
    have hcm : (3 * k.val + c.val) % 3 = c.val := by omega
    have hkd : (3 * k.val + c.val) / 3 = k.val := by omega
    simp only [hcm, hkd, Fin.eta]

def FullPath {h l : Nat} (locOK : Nat → Fin 3 → Fin (h + 1) → Prop)
    (path : Fin (l + 1) → Fin 3 × Fin (h + 1)) : Prop :=
  (∀ t : Fin (l + 1), locOK t.val (path t).1 (path t).2) ∧
  ∀ t (ht : t + 1 ≤ l),
    trans h (path ⟨t, by omega⟩).1 (path ⟨t, by omega⟩).2 (path ⟨t + 1, by omega⟩).1 (path ⟨t + 1, by omega⟩).2

theorem fwd_bwd_iff_full {h l : Nat} (locOK : Nat → Fin 3 → Fin (h + 1) → Prop)
    (j : Fin (l + 1)) (c : Fin 3) (k : Fin (h + 1)) :
    (HasFwdPath locOK j.val c k ∧ HasBwdPath (l := l) locOK (l - j.val) c k) ↔
      ∃ path, FullPath locOK path ∧ path j = (c, k) := by
  constructor
  · rintro ⟨⟨p, hpend, hpok, hptr⟩, ⟨q, hq0, hqok, hqtr⟩⟩
    let path : Fin (l + 1) → Fin 3 × Fin (h + 1) := fun t =>
      if ht : t.val ≤ j.val then p ⟨t.val, by omega⟩ else q ⟨t.val - j.val, by omega⟩
    refine ⟨path, ⟨?_, ?_⟩, ?_⟩
    · intro t
      by_cases ht : t.val ≤ j.val
      · simp only [path, dif_pos ht]; exact hpok ⟨t.val, by omega⟩
      · simp only [path, dif_neg ht]
        have hidx : l - (l - j.val) + (t.val - j.val) = t.val := by omega
        have := hqok ⟨t.val - j.val, by omega⟩
        rwa [hidx] at this
    · intro t htt
      by_cases ht1 : t + 1 ≤ j.val
      · simp only [path, dif_pos (Nat.le_of_succ_le ht1), dif_pos ht1]
        exact hptr t ht1
      · by_cases ht0 : t = j.val
        · subst ht0
          simp only [path, dif_pos le_rfl, dif_neg (by omega), hpend]
          have := hqtr 0 (by omega)
          have h0 : (⟨0, by omega⟩ : Fin (l - j.val + 1)) = 0 := rfl
          rw [h0, hq0] at this
          simpa using this
        · simp only [path, dif_neg (by omega : ¬ t ≤ j.val), dif_neg ht1]
          have htr := hqtr (t - j.val) (by omega)
          have hsub : t - j.val + 1 = t + 1 - j.val := by omega
          simpa [hsub] using htr
    · simp only [path, dif_pos le_rfl]
      exact hpend
  · rintro ⟨path, ⟨hpok, hptr⟩, hpj⟩
    refine ⟨⟨fun t => path ⟨t.val, by omega⟩, ?_, fun t => hpok ⟨t.val, by omega⟩, fun t htt => hptr t (by omega)⟩,
      ⟨fun t => path ⟨j.val + t.val, by omega⟩, ?_, fun t => ?_, fun t htt => hptr (j.val + t) (by omega)⟩⟩
    · simpa [Fin.eta] using hpj
    · simpa [Fin.eta] using hpj
    · have hidx : l - (l - j.val) + t.val = j.val + t.val := by omega
      rw [hidx]; exact hpok ⟨j.val + t.val, by omega⟩

theorem buildFwd_mono_extends (h l : Nat) (loc : Nat → Nat) (bLoc : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bLoc.gates.length) :
    ∀ (j1 j2 : Nat) (hj1 : j1 ≤ l) (hj2 : j2 ≤ l), j1 ≤ j2 →
      Extends (buildFwd h l loc bLoc hloc j1 hj1).1.2 (buildFwd h l loc bLoc hloc j2 hj2).1.2 := by
  intro j1 j2 hj1 hj2 hle
  induction j2 with
  | zero =>
    have : j1 = 0 := by omega
    subst this
    exact Extends.refl _
  | succ j2 ih =>
    by_cases hlt : j1 = j2 + 1
    · subst hlt; exact Extends.refl _
    · have hex : Extends (buildFwd h l loc bLoc hloc j2 (by omega)).1.2
          (buildFwd h l loc bLoc hloc (j2 + 1) hj2).1.2 := by
        simp only [buildFwd]
        exact (seqBuild (3 * (h + 1)) _ _).2
      exact Extends.trans (ih (by omega) (by omega)) hex

theorem buildBwd_mono_extends (h l : Nat) (loc : Nat → Nat) (bBase : Build (6 * (l + 1) + 2))
    (hloc : ∀ idx < (l + 1) * (3 * (h + 1)), loc idx < 6 * (l + 1) + 2 + bBase.gates.length) :
    ∀ (d1 d2 : Nat) (hd1 : d1 ≤ l) (hd2 : d2 ≤ l), d1 ≤ d2 →
      Extends (buildBwd h l loc bBase hloc d1 hd1).1.2 (buildBwd h l loc bBase hloc d2 hd2).1.2 := by
  intro d1 d2 hd1 hd2 hle
  induction d2 with
  | zero =>
    have : d1 = 0 := by omega
    subst this
    exact Extends.refl _
  | succ d2 ih =>
    by_cases hlt : d1 = d2 + 1
    · subst hlt; exact Extends.refl _
    · have hex : Extends (buildBwd h l loc bBase hloc d2 (by omega)).1.2
          (buildBwd h l loc bBase hloc (d2 + 1) hd2).1.2 := by
        simp only [buildBwd]
        exact (seqBuild (3 * (h + 1)) _ _).2
      exact Extends.trans (ih (by omega) (by omega)) hex

theorem full_circuit_exists (h l : Nat) :
    let inputs := 6 * (l + 1) + 2
    ∃ (C : Circuit) (tap : Bool → Fin (l + 1) → Fin 3 → Nat),
      Monotone2 C ∧ ReadsBack inputs C ∧
      C.size ≤ 45 * ((h + 1) * (l + 1)) + 2 ∧ C.output < inputs + C.size ∧
      (∀ s j c, tap s j c < inputs + C.size) ∧
      ∀ A B : Fin (l + 1) → Fin 3 → Bool,
        let x := (List.ofFn (fun j : Fin (l + 1) => List.ofFn (A j))).flatten ++
          (List.ofFn (fun j : Fin (l + 1) => List.ofFn (B j))).flatten ++ [false, true]
        let locOK := fun (j : Nat) (c : Fin 3) (k : Fin (h + 1)) =>
          if hj : j < l + 1 then A ⟨j, hj⟩ c = true ∧ B ⟨j, hj⟩ (bCol h c k) = true else False
        (evalW x C.gates C.output = true ↔ ∃ path, FullPath (l := l) locOK path) ∧
        ∀ s j c, evalW x C.gates (tap s j c) = true ↔
          ∃ path, FullPath (l := l) locOK path ∧
            (if s then bCol h (path j).1 (path j).2 else (path j).1) = c := by
  intro inputs
  let S := 3 * (h + 1)
  let bLoc := buildLoc h l
  let locW := bLoc.1.1
  let b1 := bLoc.1.2
  have hlocB : ∀ idx < (l + 1) * S, locW idx < inputs + b1.gates.length := buildLoc_bound h l
  let fwdCols := fun j hj => buildFwd h l locW b1 hlocB j hj
  let b2 := (fwdCols l le_rfl).1.2
  have hlocB2 : ∀ idx < (l + 1) * S, locW idx < inputs + b2.gates.length :=
    fun idx hidx => lt_of_lt_of_le (hlocB idx hidx) (Nat.add_le_add_left (fwdCols l le_rfl).2.1.le _)
  let bwdCols := fun d hd => buildBwd h l locW b2 hlocB2 d hd
  let b3 := (bwdCols l le_rfl).1.2
  have hext23 : Extends b2 b3 := (bwdCols l le_rfl).2.1
  have hfwdAllB : ∀ (j : Nat) (hj : j ≤ l) rem, rem < S →
      (fwdCols j hj).1.1 rem < inputs + b3.gates.length := by
    intro j hj rem hrem
    have hjb := buildFwd_bound h l locW b1 hlocB j hj rem hrem
    have hex : Extends (fwdCols j hj).1.2 b3 :=
      Extends.trans (buildFwd_mono_extends h l locW b1 hlocB j l hj le_rfl hj) hext23
    exact lt_of_lt_of_le hjb (Nat.add_le_add_left hex.le _)
  have hbwdAllB : ∀ (d : Nat) (hd : d ≤ l) rem, rem < S →
      (bwdCols d hd).1.1 rem < inputs + b3.gates.length := by
    intro d hd rem hrem
    have hdb := buildBwd_bound h l locW b2 hlocB2 d hd rem hrem
    have hex : Extends (bwdCols d hd).1.2 b3 :=
      buildBwd_mono_extends h l locW b2 hlocB2 d l hd le_rfl hd
    exact lt_of_lt_of_le hdb (Nat.add_le_add_left hex.le _)
  let reachStep : (idx : Nat) → idx < (l + 1) * S → (b0 : Build inputs) → Extends b3 b0 →
      { p : Nat × Build inputs // Extends b0 p.2 } := fun idx hidx b0 he =>
    let j := idx / S
    let rem := idx % S
    have hj : j ≤ l := by
      have : j < l + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
      omega
    have hrem : rem < S := Nat.mod_lt idx (by omega)
    let wF := (fwdCols j hj).1.1 rem
    let wB := (bwdCols (l - j) (Nat.sub_le l j)).1.1 rem
    ⟨pushAnd b0 wF wB
      (lt_of_lt_of_le (hfwdAllB j hj rem hrem) (Nat.add_le_add_left he.le _))
      (lt_of_lt_of_le (hbwdAllB (l - j) (Nat.sub_le l j) rem hrem) (Nat.add_le_add_left he.le _)),
     pushGate_extends _ _ _ _ _ _⟩
  let bReach := seqBuild ((l + 1) * S) b3 reachStep
  let reachW := bReach.1.1
  let b4 := bReach.1.2
  have hreachB : ∀ idx < (l + 1) * S, reachW idx < inputs + b4.gates.length :=
    seqBuild_bound _ _ _ (fun _ _ _ _ => by dsimp only [reachStep]; exact pushGate_bound _ _ _ _ _ _)
  let tapFStep : (idx : Nat) → idx < (l + 1) * 3 → (b0 : Build inputs) → Extends b4 b0 →
      { p : Nat × Build inputs // Extends b0 p.2 } := fun idx hidx b0 he =>
    let j := idx / 3
    let cv := idx % 3
    have hj : j < l + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
    let ws := (List.finRange (h + 1)).map (fun k => reachW (fullIdx h j ⟨cv, by omega⟩ k))
    have hws : ∀ w ∈ ws, w < inputs + b0.gates.length := by
      intro w hw
      simp only [ws, List.mem_map] at hw
      obtain ⟨k, _, rfl⟩ := hw
      exact lt_of_lt_of_le (hreachB _ (fullIdx_lt h l j (by omega) _ k)) (Nat.add_le_add_left he.le _)
    let orRes := orList b0 (6 * (l + 1)) (by omega) ws hws
    ⟨orRes.1, orRes.2.1⟩
  let bTapF := seqBuild ((l + 1) * 3) b4 tapFStep
  let tapFW := bTapF.1.1
  let b5 := bTapF.1.2
  have htapFB : ∀ idx < (l + 1) * 3, tapFW idx < inputs + b5.gates.length :=
    seqBuild_bound _ _ _ (fun _ _ _ _ => by dsimp only [tapFStep]; exact orList_bound _ _ _ _ _)
  have hreachB5 : ∀ idx < (l + 1) * S, reachW idx < inputs + b5.gates.length :=
    fun idx hidx => lt_of_lt_of_le (hreachB idx hidx) (Nat.add_le_add_left bTapF.2.le _)
  let tapTStep : (idx : Nat) → idx < (l + 1) * 3 → (b0 : Build inputs) → Extends b5 b0 →
      { p : Nat × Build inputs // Extends b0 p.2 } := fun idx hidx b0 he =>
    let j := idx / 3
    let bv := idx % 3
    have hj : j < l + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
    let ws := (List.finRange (h + 1)).map (fun k => reachW (fullIdx h j (cOf h ⟨bv, by omega⟩ k) k))
    have hws : ∀ w ∈ ws, w < inputs + b0.gates.length := by
      intro w hw
      simp only [ws, List.mem_map] at hw
      obtain ⟨k, _, rfl⟩ := hw
      exact lt_of_lt_of_le (hreachB5 _ (fullIdx_lt h l j (by omega) _ k)) (Nat.add_le_add_left he.le _)
    let orRes := orList b0 (6 * (l + 1)) (by omega) ws hws
    ⟨orRes.1, orRes.2.1⟩
  let bTapT := seqBuild ((l + 1) * 3) b5 tapTStep
  let tapTW := bTapT.1.1
  let b6 := bTapT.1.2
  have htapTB : ∀ idx < (l + 1) * 3, tapTW idx < inputs + b6.gates.length :=
    seqBuild_bound _ _ _ (fun _ _ _ _ => by dsimp only [tapTStep]; exact orList_bound _ _ _ _ _)
  have htapFB6 : ∀ idx < (l + 1) * 3, tapFW idx < inputs + b6.gates.length :=
    fun idx hidx => lt_of_lt_of_le (htapFB idx hidx) (Nat.add_le_add_left bTapT.2.le _)
  let outWs := [tapFW 0, tapFW 1, tapFW 2]
  have houtWs : ∀ w ∈ outWs, w < inputs + b6.gates.length := by
    intro w hw
    simp only [outWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact htapFB6 _ (by omega)
  let outRes := orList b6 (6 * (l + 1)) (by omega) outWs houtWs
  let bFinal := outRes.1.2
  let outW := outRes.1.1
  let C : Circuit := ⟨bFinal.gates, outW⟩
  let tap : Bool → Fin (l + 1) → Fin 3 → Nat := fun s j c =>
    if s then tapTW (3 * j.val + c.val) else tapFW (3 * j.val + c.val)
  refine ⟨C, tap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases bFinal.mono g hg with ⟨h1 | h1, h2⟩
    · exact ⟨by simp [h1], h2⟩
    · exact ⟨by simp [h1], h2⟩
  · intro j hj i hi
    exact bFinal.reads j hj i hi
  · have hs1 : b1.gates.length ≤ 3 * ((h + 1) * (l + 1)) := buildLoc_size h l
    have hs2 : b2.gates.length ≤ b1.gates.length + l * (4 * S) := buildFwd_size h l locW b1 hlocB l le_rfl
    have hs3 : b3.gates.length ≤ b2.gates.length + l * (4 * S) := buildBwd_size h l locW b2 hlocB2 l le_rfl
    have hs4 : b4.gates.length ≤ b3.gates.length + ((l + 1) * S) * 1 :=
      seqBuild_size _ b3 1 reachStep (fun _ _ b0 _ => by dsimp only [reachStep]; unfold pushAnd; rw [pushGate_size])
    have hs5 : b5.gates.length ≤ b4.gates.length + ((l + 1) * 3) * h :=
      seqBuild_size _ b4 h tapFStep (fun _ _ b0 _ => by
        dsimp [tapFStep]
        refine le_trans (orList_size b0 (6 * (l + 1)) (by omega) _ _) ?_
        simp only [List.length_map, List.length_finRange]
        omega)
    have hs6 : b6.gates.length ≤ b5.gates.length + ((l + 1) * 3) * h :=
      seqBuild_size _ b5 h tapTStep (fun _ _ b0 _ => by
        dsimp [tapTStep]
        refine le_trans (orList_size b0 (6 * (l + 1)) (by omega) _ _) ?_
        simp only [List.length_map, List.length_finRange]
        omega)
    have hs7 : bFinal.gates.length ≤ b6.gates.length + 2 := by
      have := orList_size b6 (6 * (l + 1)) (by omega) outWs houtWs
      simpa [outWs] using this
    have hhl1 : l * (4 * S) ≤ 12 * ((h + 1) * (l + 1)) := by
      have : l * (4 * S) = 12 * ((h + 1) * l) := by simp [S]; ring
      rw [this]
      exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left (h + 1) (Nat.le_succ l))
    have hhl2 : (l + 1) * S = 3 * ((h + 1) * (l + 1)) := by simp [S]; ring
    have hhl3 : (l + 1) * 3 * h ≤ 3 * ((h + 1) * (l + 1)) := by
      have : (l + 1) * 3 * h = 3 * (h * (l + 1)) := by ring
      rw [this]
      exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (l + 1) (Nat.le_succ h))
    change bFinal.gates.length ≤ 45 * ((h + 1) * (l + 1)) + 2
    omega
  · exact outRes.2.2
  · intro s j c
    have hextOut : Extends b6 bFinal := outRes.2.1
    cases s
    · simp only [tap]
      exact lt_of_lt_of_le (htapFB6 _ (by omega)) (Nat.add_le_add_left hextOut.le _)
    · simp only [tap]
      exact lt_of_lt_of_le (htapTB _ (by omega)) (Nat.add_le_add_left hextOut.le _)
  · intro A B x locOK
    have hx : x.length = inputs := input_len A B
    have hxf : evalW x b1.gates (6 * (l + 1)) = false := by
      rw [evalW_input _ _ _ (by rw [hx]; omega)]
      exact input_false A B
    have hlocE : ∀ j (hj : j ≤ l) c k, evalW x b1.gates (locW (fullIdx h j c k)) = true ↔ locOK j c k := by
      intro j hj c k
      have hev := buildLoc_eval h l A B ⟨j, by omega⟩ c k
      dsimp only [locOK]
      rw [dif_pos (by omega)]
      exact hev
    have hxf2 : evalW x b2.gates (6 * (l + 1)) = false := by
      rw [(fwdCols l le_rfl).2.1.evalW x hx _ (by omega)]; exact hxf
    have hlocE2 : ∀ j (hj : j ≤ l) c k, evalW x b2.gates (locW (fullIdx h j c k)) = true ↔ locOK j c k := by
      intro j hj c k
      rw [(fwdCols l le_rfl).2.1.evalW x hx _ (hlocB _ (fullIdx_lt h l j hj c k))]
      exact hlocE j hj c k
    have hreachE : ∀ (j : Fin (l + 1)) (c : Fin 3) (k : Fin (h + 1)),
        evalW x b4.gates (reachW (fullIdx h j.val c k)) = true ↔
          ∃ path, FullPath locOK path ∧ path j = (c, k) := by
      intro j c k
      let P : Nat → Prop := fun idx =>
        let jv := idx / S
        let rem := idx % S
        if hj : jv < l + 1 then
          ∃ path, FullPath locOK path ∧ path ⟨jv, hj⟩ = (⟨rem % 3, by omega⟩, ⟨rem / 3, by
            have : rem < S := Nat.mod_lt idx (by omega); omega⟩)
        else False
      have hs := seqBuild_eval ((l + 1) * S) b3 reachStep x hx P
        (fun _ _ _ _ => by dsimp only [reachStep]; exact pushAnd_bound _ _ _ _ _)
        (fun idx hidx b0 he => by
          dsimp [reachStep]
          rw [pushAnd_eval _ _ _ _ _ x hx]
          have hj : idx / S < l + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
          have hjle : idx / S ≤ l := Nat.lt_succ_iff.1 hj
          have hrem : idx % S < S := Nat.mod_lt idx (by omega)
          have h1 : Extends (buildFwd h l locW b1 hlocB (idx / S) hjle).1.2 b0 :=
            Extends.trans (Extends.trans (buildFwd_mono_extends h l locW b1 hlocB (idx / S) l hjle le_rfl hjle) hext23) he
          have h2 : Extends (buildBwd h l locW b2 hlocB2 (l - idx / S) (Nat.sub_le l _)).1.2 b0 :=
            Extends.trans (buildBwd_mono_extends h l locW b2 hlocB2 (l - idx / S) l (Nat.sub_le l _) le_rfl (Nat.sub_le l _)) he
          dsimp only [fwdCols, bwdCols]
          rw [h1.evalW x hx _ (buildFwd_bound h l locW b1 hlocB _ _ _ hrem)]
          rw [h2.evalW x hx _ (buildBwd_bound h l locW b2 hlocB2 _ _ _ hrem)]
          have heF := buildFwd_eval h l locW b1 hlocB x hx hxf locOK hlocE (idx / S) hjle
            ⟨idx % S % 3, by omega⟩ ⟨idx % S / 3, by omega⟩
          have heB := buildBwd_eval h l locW b2 hlocB2 x hx hxf2 locOK hlocE2 (l - idx / S) (Nat.sub_le l _)
            ⟨idx % S % 3, by omega⟩ ⟨idx % S / 3, by omega⟩
          have hidxS : colStateIdx h ⟨idx % S % 3, by omega⟩ ⟨idx % S / 3, by omega⟩ = idx % S := by
            simp only [colStateIdx]; omega
          rw [hidxS] at heF heB
          rw [heF, heB, fwd_bwd_iff_full locOK ⟨idx / S, hj⟩]
          dsimp only [P]
          rw [dif_pos hj])
        (fullIdx h j.val c k) (fullIdx_lt h l j.val (by omega) c k)
      rw [hs]
      dsimp only [P, S]
      simp only [fullIdx_div, fullIdx_mod, dif_pos j.isLt]
      have hcm : (3 * k.val + c.val) % 3 = c.val := by omega
      have hkd : (3 * k.val + c.val) / 3 = k.val := by omega
      simp only [hcm, hkd, Fin.eta]
    have hxf4 : evalW x b4.gates (6 * (l + 1)) = false := by
      rw [(Extends.trans (Extends.trans (fwdCols l le_rfl).2.1 hext23) bReach.2).evalW x hx _ (by omega)]
      exact hxf
    have htapFE : ∀ (j : Fin (l + 1)) (c : Fin 3),
        evalW x b5.gates (tapFW (3 * j.val + c.val)) = true ↔
          ∃ path, FullPath locOK path ∧ (path j).1 = c := by
      intro j c
      let P : Nat → Prop := fun idx =>
        if hj : idx / 3 < l + 1 then
          ∃ path, FullPath locOK path ∧ (path ⟨idx / 3, hj⟩).1 = ⟨idx % 3, by omega⟩
        else False
      have hs := seqBuild_eval ((l + 1) * 3) b4 tapFStep x hx P
        (fun _ _ _ _ => by dsimp only [tapFStep]; exact orList_bound _ _ _ _ _)
        (fun idx hidx b0 he => by
          dsimp only [tapFStep]
          have hj : idx / 3 < l + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
          have hf0 : evalW x b0.gates (6 * (l + 1)) = false := by
            rw [he.evalW x hx _ (by omega)]; exact hxf4
          rw [orList_eval b0 (6 * (l + 1)) (by omega) _ _ x hx hf0]
          dsimp only [P]
          rw [dif_pos hj]
          constructor
          · rintro ⟨w, hw, hv⟩
            simp only [List.mem_map] at hw
            obtain ⟨k, _, rfl⟩ := hw
            rw [he.evalW x hx _ (hreachB _ (fullIdx_lt h l (idx / 3) (by omega) _ k))] at hv
            obtain ⟨path, hp, hpj⟩ := (hreachE ⟨idx / 3, hj⟩ ⟨idx % 3, by omega⟩ k).1 hv
            exact ⟨path, hp, by rw [hpj]⟩
          · rintro ⟨path, hp, hpc⟩
            let k := (path ⟨idx / 3, hj⟩).2
            refine ⟨reachW (fullIdx h (idx / 3) ⟨idx % 3, by omega⟩ k),
              List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
            rw [he.evalW x hx _ (hreachB _ (fullIdx_lt h l (idx / 3) (by omega) _ k))]
            exact (hreachE ⟨idx / 3, hj⟩ ⟨idx % 3, by omega⟩ k).2 ⟨path, hp, Prod.ext hpc rfl⟩)
        (3 * j.val + c.val) (by omega)
      rw [hs]
      dsimp only [P]
      have hd : (3 * j.val + c.val) / 3 = j.val := by omega
      have hm : (3 * j.val + c.val) % 3 = c.val := by omega
      simp only [hd, hm, dif_pos j.isLt, Fin.eta]
    have hxf5 : evalW x b5.gates (6 * (l + 1)) = false := by
      rw [bTapF.2.evalW x hx _ (by omega)]; exact hxf4
    have htapTE : ∀ (j : Fin (l + 1)) (b : Fin 3),
        evalW x b6.gates (tapTW (3 * j.val + b.val)) = true ↔
          ∃ path, FullPath locOK path ∧ bCol h (path j).1 (path j).2 = b := by
      intro j b
      let P : Nat → Prop := fun idx =>
        if hj : idx / 3 < l + 1 then
          ∃ path, FullPath locOK path ∧
            bCol h (path ⟨idx / 3, hj⟩).1 (path ⟨idx / 3, hj⟩).2 = ⟨idx % 3, by omega⟩
        else False
      have hs := seqBuild_eval ((l + 1) * 3) b5 tapTStep x hx P
        (fun _ _ _ _ => by dsimp only [tapTStep]; exact orList_bound _ _ _ _ _)
        (fun idx hidx b0 he => by
          dsimp only [tapTStep]
          have hj : idx / 3 < l + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
          have hf0 : evalW x b0.gates (6 * (l + 1)) = false := by
            rw [he.evalW x hx _ (by omega)]; exact hxf5
          rw [orList_eval b0 (6 * (l + 1)) (by omega) _ _ x hx hf0]
          dsimp only [P]
          rw [dif_pos hj]
          constructor
          · rintro ⟨w, hw, hv⟩
            simp only [List.mem_map] at hw
            obtain ⟨k, _, rfl⟩ := hw
            rw [(Extends.trans bTapF.2 he).evalW x hx _ (hreachB _ (fullIdx_lt h l (idx / 3) (by omega) _ k))] at hv
            obtain ⟨path, hp, hpj⟩ := (hreachE ⟨idx / 3, hj⟩ (cOf h ⟨idx % 3, by omega⟩ k) k).1 hv
            refine ⟨path, hp, ?_⟩
            rw [hpj]
            exact (bCol_eq_iff h _ _ k).2 rfl
          · rintro ⟨path, hp, hpb⟩
            let k := (path ⟨idx / 3, hj⟩).2
            refine ⟨reachW (fullIdx h (idx / 3) (cOf h ⟨idx % 3, by omega⟩ k) k),
              List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩, ?_⟩
            rw [(Extends.trans bTapF.2 he).evalW x hx _ (hreachB _ (fullIdx_lt h l (idx / 3) (by omega) _ k))]
            exact (hreachE ⟨idx / 3, hj⟩ (cOf h ⟨idx % 3, by omega⟩ k) k).2
              ⟨path, hp, Prod.ext ((bCol_eq_iff h _ _ k).1 hpb) rfl⟩)
        (3 * j.val + b.val) (by omega)
      rw [hs]
      dsimp only [P]
      have hd : (3 * j.val + b.val) / 3 = j.val := by omega
      have hm : (3 * j.val + b.val) % 3 = b.val := by omega
      simp only [hd, hm, dif_pos j.isLt, Fin.eta]
    have hxf6 : evalW x b6.gates (6 * (l + 1)) = false := by
      rw [bTapT.2.evalW x hx _ (by omega)]; exact hxf5
    have hextOut : Extends b6 bFinal := outRes.2.1
    have htapAll : ∀ s j c, evalW x C.gates (tap s j c) = true ↔
        ∃ path, FullPath locOK path ∧
          (if s then bCol h (path j).1 (path j).2 else (path j).1) = c := by
      intro s j c
      change evalW x bFinal.gates (tap s j c) = true ↔ _
      cases s
      · simp only [tap, Bool.false_eq_true, ↓reduceIte]
        rw [(Extends.trans bTapT.2 hextOut).evalW x hx _ (htapFB _ (by omega))]
        exact htapFE j c
      · simp only [tap, ↓reduceIte]
        rw [hextOut.evalW x hx _ (htapTB _ (by omega))]
        exact htapTE j c
    refine ⟨?_, htapAll⟩
    change evalW x bFinal.gates outW = true ↔ _
    rw [orList_eval b6 (6 * (l + 1)) (by omega) outWs houtWs x hx hxf6]
    simp only [outWs, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨w, rfl | rfl | rfl, hv⟩
      · rw [bTapT.2.evalW x hx _ (htapFB 0 (by omega))] at hv
        obtain ⟨path, hp, _⟩ := (htapFE 0 0).1 hv
        exact ⟨path, hp⟩
      · rw [bTapT.2.evalW x hx _ (htapFB 1 (by omega))] at hv
        obtain ⟨path, hp, _⟩ := (htapFE 0 1).1 hv
        exact ⟨path, hp⟩
      · rw [bTapT.2.evalW x hx _ (htapFB 2 (by omega))] at hv
        obtain ⟨path, hp, _⟩ := (htapFE 0 2).1 hv
        exact ⟨path, hp⟩
    · rintro ⟨path, hp⟩
      generalize hc0 : (path 0).1 = c0
      fin_cases c0
      · refine ⟨tapFW 0, Or.inl rfl, ?_⟩
        rw [bTapT.2.evalW x hx _ (htapFB 0 (by omega))]
        exact (htapFE 0 0).2 ⟨path, hp, hc0⟩
      · refine ⟨tapFW 1, Or.inr (Or.inl rfl), ?_⟩
        rw [bTapT.2.evalW x hx _ (htapFB 1 (by omega))]
        exact (htapFE 0 1).2 ⟨path, hp, hc0⟩
      · refine ⟨tapFW 2, Or.inr (Or.inr rfl), ?_⟩
        rw [bTapT.2.evalW x hx _ (htapFB 2 (by omega))]
        exact (htapFE 0 2).2 ⟨path, hp, hc0⟩

end GridCircuit

end PEqualNP.Outside.L_lib_1764_aux

theorem PEqualNP.Outside.L_lib_1764 : (∀ (h l : Nat),
  let I := Fin (h+1)
  let J := Fin (l+1)
  let V := I × J
  let N := (h+1)*(l+1)
  let adj := fun (a b : V) =>
    (a.1 = b.1 ∧ (a.2.val+1 = b.2.val ∨ b.2.val+1 = a.2.val)) ∨
    (a.2 = b.2 ∧ (a.1.val+1 = b.1.val ∨ b.1.val+1 = a.1.val))
  let proper := fun (f : V → Fin 3) => ∀ a b : V, adj a b → f a ≠ f b
  let pos := fun (s : Bool) (j : J) => ((if s then Fin.last h else (0 : I)), j)
  let sideWord := fun (A : J → Fin 3 → Bool) =>
    (List.ofFn (fun j : J => List.ofFn (A j))).flatten
  let inputs := 6*(l+1)+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Bool → J → Fin 3 → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size ≤ 45*N+2 ∧ C.output < inputs+C.size ∧
    (∀ s j c, tap s j c < inputs+C.size) ∧
    ∀ A B : J → Fin 3 → Bool,
      let ws := C.wires (sideWord A ++ sideWord B ++ [false,true])
      let good := fun (f : V → Fin 3) => proper f ∧ ∀ j : J,
        A j (f (pos false j)) = true ∧ B j (f (pos true j)) = true
      (ws.getD C.output false = true ↔ ∃ f, good f) ∧
      ∀ s j c, (ws.getD (tap s j c) false = true ↔ ∃ f, good f ∧ f (pos s j) = c)) := by
  intro h l I J V N adj proper pos sideWord inputs
  obtain ⟨C, tap, hmono, hreads, hsize, hout, htapB, hspec⟩ :=
    PEqualNP.Outside.L_lib_1764_aux.full_circuit_exists h l
  refine ⟨C, tap, hmono, hreads, hsize, hout, htapB, ?_⟩
  intro A B ws good
  obtain ⟨hOut, hTap⟩ := hspec A B
  have hGoodPath : ∀ s (j : J) (c : Fin 3),
      (∃ path, PEqualNP.Outside.L_lib_1764_aux.FullPath
        (fun jv cv k => if hj : jv < l + 1 then
          A ⟨jv, hj⟩ cv = true ∧ B ⟨jv, hj⟩ (PEqualNP.Outside.L_lib_1764_aux.bCol h cv k) = true else False)
        path ∧ (if s then PEqualNP.Outside.L_lib_1764_aux.bCol h (path j).1 (path j).2 else (path j).1) = c) ↔
      ∃ f, good f ∧ f (pos s j) = c := by
    intro s j c
    constructor
    · rintro ⟨path, ⟨hpok, hptr⟩, hpc⟩
      obtain ⟨f, hfprop, hfbdy⟩ := PEqualNP.Outside.L_lib_1764_aux.path_to_proper adj (fun a b => Iff.rfl) path hptr
      refine ⟨f, ⟨hfprop, fun j' => ?_⟩, ?_⟩
      · have hok := hpok j'
        dsimp only at hok
        rw [dif_pos j'.isLt] at hok
        simp only [Fin.eta] at hok
        simp only [pos, Bool.false_eq_true, ↓reduceIte]
        rw [(hfbdy j').1, (hfbdy j').2]
        exact hok
      · cases s
        · simp only [pos, Bool.false_eq_true, ↓reduceIte]
          rw [(hfbdy j).1]
          exact hpc
        · simp only [pos, ↓reduceIte]
          rw [(hfbdy j).2]
          exact hpc
    · rintro ⟨f, ⟨hfprop, hfbdy⟩, hfc⟩
      obtain ⟨path, hpbdy, hptr⟩ := PEqualNP.Outside.L_lib_1764_aux.proper_to_path adj (fun a b => Iff.rfl) f hfprop
      refine ⟨path, ⟨fun t => ?_, hptr⟩, ?_⟩
      · dsimp only
        rw [dif_pos t.isLt]
        simp only [Fin.eta]
        rw [(hpbdy t).2, (hpbdy t).1]
        have hfb := hfbdy t
        simp only [pos, Bool.false_eq_true, ↓reduceIte] at hfb
        exact hfb
      · cases s
        · simp only [pos, Bool.false_eq_true, ↓reduceIte] at hfc ⊢
          rw [(hpbdy j).1]
          exact hfc
        · simp only [pos, ↓reduceIte] at hfc ⊢
          rw [(hpbdy j).2]
          exact hfc
  have hGoodAny : (∃ path, PEqualNP.Outside.L_lib_1764_aux.FullPath (l := l)
        (fun jv cv k => if hj : jv < l + 1 then
          A ⟨jv, hj⟩ cv = true ∧ B ⟨jv, hj⟩ (PEqualNP.Outside.L_lib_1764_aux.bCol h cv k) = true else False)
        path) ↔ ∃ f, good f := by
    constructor
    · rintro ⟨path, hp⟩
      obtain ⟨f, hg, _⟩ := (hGoodPath false 0 (path 0).1).1 ⟨path, hp, rfl⟩
      exact ⟨f, hg⟩
    · rintro ⟨f, hg⟩
      obtain ⟨path, hp, _⟩ := (hGoodPath false 0 (f (pos false 0))).2 ⟨f, hg, rfl⟩
      exact ⟨path, hp⟩
  have hevOut : (ws.getD C.output false = true) =
      (PEqualNP.Outside.L_lib_1764_aux.evalW (sideWord A ++ sideWord B ++ [false, true]) C.gates C.output = true) := by
    simp only [ws, sideWord, PEqualNP.Outside.L_lib_1764_aux.evalW,
      PEqualNP.CircuitLowerBounds.Circuit.wires]
  refine ⟨?_, ?_⟩
  · rw [hevOut, hOut, hGoodAny]
  · intro s j c
    have hevTap : (ws.getD (tap s j c) false = true) =
        (PEqualNP.Outside.L_lib_1764_aux.evalW (sideWord A ++ sideWord B ++ [false, true]) C.gates (tap s j c) = true) := by
      simp only [ws, sideWord, PEqualNP.Outside.L_lib_1764_aux.evalW,
        PEqualNP.CircuitLowerBounds.Circuit.wires]
    rw [hevTap, hTap s j c, hGoodPath s j c]
