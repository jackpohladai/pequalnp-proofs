import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97037__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (1334440654591915542993625911497130495 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (1229782938247303455 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (1431655767 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (1 : ℕ).testBit (tableIndex x)

def rowVec (n r : Nat) : Fin n → Bool :=
  fun j => r.testBit j.val

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else x ⟨j.val - 1, by omega⟩

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def SVal.eval (ws : List Bool) : SVal → Bool
  | SVal.c b => b
  | SVal.w idx => ws.getD idx false

def svGet (mp : List SVal) (k : Nat) : SVal :=
  mp.getD k (SVal.c false)

def initMap (n : Nat) (i : Fin (n + 1)) (b : Bool) : List SVal :=
  List.ofFn fun j : Fin (n + 1) =>
    if j.val < i.val then SVal.w j.val
    else if j.val = i.val then SVal.c b
    else SVal.w (j.val - 1)

def stepAnd2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c false, _ => (SVal.c false, none)
  | _, SVal.c false => (SVal.c false, none)
  | SVal.c true, v => (v, none)
  | v, SVal.c true => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.and, [i1, i2]⟩)

def stepOr2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c true, _ => (SVal.c true, none)
  | _, SVal.c true => (SVal.c true, none)
  | SVal.c false, v => (v, none)
  | v, SVal.c false => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.or, [i1, i2]⟩)

def stepNot1 (a1 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1 with
  | SVal.c v => (SVal.c (!v), none)
  | SVal.w i1 => (SVal.w nextW, some ⟨GateOp.not, [i1]⟩)

def stepGate (g : Gate) (mp : List SVal) (nextW : Nat) : SVal × Option Gate :=
  match g.op, g.inputs with
  | GateOp.and, [] => (SVal.c true, none)
  | GateOp.and, [k1] => (svGet mp k1, none)
  | GateOp.and, [k1, k2] => stepAnd2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.or, [] => (SVal.c false, none)
  | GateOp.or, [k1] => (svGet mp k1, none)
  | GateOp.or, [k1, k2] => stepOr2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.not, [] => (SVal.c true, none)
  | GateOp.not, k1 :: _ => stepNot1 (svGet mp k1) nextW
  | _, _ => (SVal.c false, none)

def reduceGates : Nat → List Gate → List SVal → List SVal × List Gate
  | _, [], mp => (mp, [])
  | nextW, g :: gs, mp =>
    let res := stepGate g mp nextW
    match res.2 with
    | none => reduceGates nextW gs (mp ++ [res.1])
    | some g' =>
      let recRes := reduceGates (nextW + 1) gs (mp ++ [res.1])
      (recRes.1, g' :: recRes.2)

def foldWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem getD_append_lt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : k < xs.length) :
    (xs ++ [y]).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem getD_append_eq {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem getD_append_gt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : xs.length < k) :
    (xs ++ [y]).getD k d = d := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem svGet_append_lt (mp : List SVal) (sv : SVal) (k : Nat) (hk : k < mp.length) :
    svGet (mp ++ [sv]) k = svGet mp k := getD_append_lt mp sv (SVal.c false) k hk

private theorem svGet_append_eq (mp : List SVal) (sv : SVal) :
    svGet (mp ++ [sv]) mp.length = sv := getD_append_eq mp sv (SVal.c false)

private theorem svGet_append_gt (mp : List SVal) (sv : SVal) (k : Nat) (hk : mp.length < k) :
    svGet (mp ++ [sv]) k = SVal.c false := getD_append_gt mp sv (SVal.c false) k hk

private theorem eval_sval_append (ws : List Bool) (v : Bool) (sv : SVal)
    (hlt : ∀ idx, sv = SVal.w idx → idx < ws.length) :
    SVal.eval (ws ++ [v]) sv = SVal.eval ws sv := by
  cases sv with
  | c b => rfl
  | w idx => exact getD_append_lt ws v false idx (hlt idx rfl)

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : n ≤ k) :
    (List.ofFn f).getD k d = d := by
  rw [List.getD_eq_default]
  simpa using hk

private theorem stepAnd2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepAnd2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 && SVal.eval wSmall a2) = SVal.eval wSmall (stepAnd2 a1 a2 nextW).1 ∧
              (∀ idx, (stepAnd2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepAnd2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 && SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | false => simp [stepAnd2, SVal.eval]
    | true =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepAnd2, SVal.eval]
      | w i2 => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | false => simp [stepAnd2, SVal.eval]
      | true => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepAnd2, SVal.eval, GateOp.eval]

private theorem stepOr2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepOr2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 || SVal.eval wSmall a2) = SVal.eval wSmall (stepOr2 a1 a2 nextW).1 ∧
              (∀ idx, (stepOr2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepOr2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 || SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | true => simp [stepOr2, SVal.eval]
    | false =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepOr2, SVal.eval]
      | w i2 => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | true => simp [stepOr2, SVal.eval]
      | false => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepOr2, SVal.eval, GateOp.eval]

private theorem stepNot1_spec (a1 : SVal) (nextW : Nat) (wSmall : List Bool) :
    match (stepNot1 a1 nextW).2 with
    | none => (!(SVal.eval wSmall a1)) = SVal.eval wSmall (stepNot1 a1 nextW).1 ∧
              (∀ idx, (stepNot1 a1 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepNot1 a1 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (!(SVal.eval wSmall a1)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 => simp [stepNot1, SVal.eval]
  | w i1 => simp [stepNot1, SVal.eval, GateOp.eval]

private theorem stepGate_spec (g : Gate) (mp : List SVal) (nextW : Nat) (wBig wSmall : List Bool)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (match (stepGate g mp nextW).2 with
    | none =>
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = SVal.eval wSmall (stepGate g mp nextW).1 ∧
      (∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW)
    | some g' =>
      (stepGate g mp nextW).1 = SVal.w nextW ∧
      (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)) := by
  have hlt_svGet : ∀ k idx, svGet mp k = SVal.w idx → idx < nextW := by
    intro k idx hk
    unfold svGet at hk
    by_cases hkl : k < mp.length
    · rw [List.getD_eq_getElem _ _ hkl] at hk
      exact hlt _ (List.getElem_mem hkl) idx hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)] at hk
      cases hk
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      rw [hmap k1, hmap k2]
      exact stepAnd2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      rw [hmap k1, hmap k2]
      exact stepOr2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · change (match (stepNot1 (svGet mp k1) nextW).2 with
        | none => (!(wBig.getD k1 false)) = SVal.eval wSmall (stepNot1 (svGet mp k1) nextW).1 ∧
                  ∀ (idx : ℕ), (stepNot1 (svGet mp k1) nextW).1 = SVal.w idx → idx < nextW
        | some g' => (stepNot1 (svGet mp k1) nextW).1 = SVal.w nextW ∧
                  (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                  (!(wBig.getD k1 false)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false))
      rw [hmap k1]
      exact stepNot1_spec (svGet mp k1) nextW wSmall

private theorem reduceGates_inv (gs : List Gate) (nextW : Nat) (mp : List SVal) (wBig wSmall : List Bool)
    (hwB : wBig.length = mp.length)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let res := reduceGates nextW gs mp
    res.2.length ≤ gs.length ∧
    (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (∀ k, (foldWires gs wBig).getD k false = SVal.eval (foldWires res.2 wSmall) (svGet res.1 k)) := by
  induction gs generalizing nextW mp wBig wSmall with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), hmap⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    have hspec := stepGate_spec g mp nextW wBig wSmall hwS hlt hmap hg
    set vBig := g.op.eval (g.inputs.map fun i => wBig.getD i false)
    have hwB' : (wBig ++ [vBig]).length = (mp ++ [(stepGate g mp nextW).1]).length := by
      simp [hwB]
    simp only [reduceGates, foldWires, List.foldl_cons]
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      rw [hopt] at hspec
      have hres1 : ∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW := hspec.2
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact hlt sv h idx hidx
        · simp only [List.mem_singleton] at h
          subst h
          exact hres1 idx hidx
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval wSmall (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq]
            exact hspec.1
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih nextW (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) wSmall hwB' hwS hlt' hmap' hgs
      refine ⟨Nat.le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2⟩
    | some g' =>
      rw [hopt] at hspec
      have hres1 : (stepGate g mp nextW).1 = SVal.w nextW := hspec.1
      have hg' : g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 := hspec.2.1
      have hev : vBig = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := hspec.2.2
      set vSmall := g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)
      have hwS' : (wSmall ++ [vSmall]).length = nextW + 1 := by simp [hwS]
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW + 1 := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact Nat.lt_trans (hlt sv h idx hidx) (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h
          rw [h, hres1] at hidx
          injection hidx with heq
          omega
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval (wSmall ++ [vSmall]) (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          have hsub : ∀ idx, svGet mp k = SVal.w idx → idx < wSmall.length := by
            intro idx hidx
            unfold svGet at hidx
            rw [List.getD_eq_getElem _ _ hk1m] at hidx
            exact hwS ▸ hlt _ (List.getElem_mem hk1m) idx hidx
          rw [eval_sval_append wSmall vSmall (svGet mp k) hsub]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq, hres1, SVal.eval, ← hwS, getD_append_eq]
            exact hev
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) (wSmall ++ [vSmall]) hwB' hwS' hlt' hmap' hgs
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_cons.mp hg0 with rfl | hmem
        · exact hg'
        · exact hrec.2.1 g0 hmem
      · intro k
        have hk_eq := hrec.2.2 k
        simp only [foldWires, List.foldl_cons, vBig, vSmall] at hk_eq ⊢
        exact hk_eq

private theorem stepGate_eq_indep (g : Gate) (mp : List SVal) (nextW : Nat) (w0 w1 : List Bool) (g' : Gate)
    (hsome : (stepGate g mp nextW).2 = some g')
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | false => simp [stepAnd2, hsv1] at hsome
        | true => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
          | w i2 => simp [stepAnd2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | true => simp [stepOr2, hsv1] at hsome
        | false => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
          | w i2 => simp [stepOr2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 => simp [stepNot1, hsv1] at hsome
      | w i1 =>
        have e1 := heq k1 ⟨i1, hsv1⟩
        change (!(w0.getD k1 false)) = (!(w1.getD k1 false))
        rw [e1]

private theorem reduceGates_len_le (nextW : Nat) (gs : List Gate) (mp : List SVal) :
    (reduceGates nextW gs mp).2.length ≤ gs.length := by
  induction gs generalizing nextW mp with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [reduceGates]
    cases (stepGate g mp nextW).2 with
    | none => exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih _ _)

private theorem reduceGates_eq_len_indep (gs : List Gate) (nextW : Nat) (mp : List SVal) (w0 w1 : List Bool)
    (hlen : (reduceGates nextW gs mp).2.length = gs.length)
    (hw0 : w0.length = mp.length)
    (hw1 : w1.length = mp.length)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    (∀ k, (∃ idx, svGet (reduceGates nextW gs mp).1 k = SVal.w idx) →
      (foldWires gs w0).getD k false = (foldWires gs w1).getD k false) := by
  induction gs generalizing nextW mp w0 w1 with
  | nil => exact heq
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    simp only [reduceGates] at hlen ⊢
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      exfalso
      simp only [hopt] at hlen
      have hle := reduceGates_len_le nextW gs (mp ++ [(stepGate g mp nextW).1])
      simp only [List.length_cons] at hlen
      omega
    | some g' =>
      simp only [hopt, List.length_cons, Nat.succ.injEq] at hlen
      have hv : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) :=
        stepGate_eq_indep g mp nextW w0 w1 g' hopt hg heq
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      have hw0' : (w0 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw0]
      have hw1' : (w1 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw1]
      have heq' : ∀ k, (∃ idx, svGet (mp ++ [(stepGate g mp nextW).1]) k = SVal.w idx) →
          (w0 ++ [v0]).getD k false = (w1 ++ [v0]).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk1 : k < mp.length
        · have hk10 : k < w0.length := hw0 ▸ hk1
          have hk11 : k < w1.length := hw1 ▸ hk1
          rw [svGet_append_lt mp _ k hk1] at hidx
          rw [getD_append_lt w0 v0 false k hk10, getD_append_lt w1 v0 false k hk11]
          exact heq k ⟨idx, hidx⟩
        · by_cases hk2 : k = mp.length
          · subst hk2
            rw [← hw0, getD_append_eq, hw0, ← hw1, getD_append_eq]
          · have hkgt : mp.length < k := by omega
            rw [svGet_append_gt mp _ k hkgt] at hidx
            cases hidx
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (w0 ++ [v0]) (w1 ++ [v0]) hlen hw0' hw1' hgs heq'
      intro k hk
      have hk_eq := hrec k hk
      simp only [foldWires, List.foldl_cons, v0, hv] at hk_eq ⊢
      exact hk_eq

theorem essential_drop {n : Nat} (i : Fin (n + 1)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y1 : Fin n → Bool) (h_nc : g y0 ≠ g y1)
    (m : Nat) (h_sub : ∀ t : Nat, HasCircuitSize n g t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  set res := reduceGates n C.gates (initMap n i b)
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  have hinv : ∀ x : Fin n → Bool,
      res.2.length ≤ C.gates.length ∧
      (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires res.2 (List.ofFn x)) (svGet res.1 k)) :=
    fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan
  cases hsvOut : svGet res.1 C.output with
  | c bv =>
    exfalso
    have hy0 : g y0 = bv := by
      have h0 := (hinv y0).2.2 C.output
      rw [hsvOut, SVal.eval] at h0
      rw [← h_eq y0, ← hev (insertBit i b y0)]
      exact h0
    have hy1 : g y1 = bv := by
      have h1 := (hinv y1).2.2 C.output
      rw [hsvOut, SVal.eval] at h1
      rw [← h_eq y1, ← hev (insertBit i b y1)]
      exact h1
    exact h_nc (hy0.trans hy1.symm)
  | w outIdx =>
    have hlt_len : res.2.length < C.gates.length := by
      by_contra hnot
      have hle := (hinv y0).1
      have heq_len : res.2.length = C.gates.length := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      have heq01 : ∀ k, (∃ idx, svGet (initMap n i b) k = SVal.w idx) →
          (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk : k < n + 1
        · rw [getD_ofFn x0 false k hk, getD_ofFn x1 false k hk]
          have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ i := by
            intro heq_fin
            have hki : k = i.val := congrArg Fin.val heq_fin
            unfold svGet initMap at hidx
            rw [getD_ofFn _ (SVal.c false) k hk] at hidx
            dsimp only at hidx
            by_cases h1 : k < i.val <;> simp_all
          exact h_diff ⟨k, hk⟩ hne
        · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
          rw [getD_ofFn_ge x0 false k hkge, getD_ofFn_ge x1 false k hkge]
      have h_eq_out := reduceGates_eq_len_indep C.gates n (initMap n i b) (List.ofFn x0) (List.ofFn x1)
        heq_len (by simp [initMap]) (by simp [initMap]) hfan heq01 C.output ⟨outIdx, hsvOut⟩
      have hf0 : f x0 = (foldWires C.gates (List.ofFn x0)).getD C.output false := (hev x0).symm
      have hf1 : f x1 = (foldWires C.gates (List.ofFn x1)).getD C.output false := (hev x1).symm
      exact h_ess (hf0.trans (h_eq_out.trans hf1.symm))
    let C' : Circuit := ⟨res.2, outIdx⟩
    have hC' : FanInTwo C' := (hinv y0).2.1
    have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
      intro x
      change SVal.eval (foldWires res.2 (List.ofFn x)) (SVal.w outIdx) = g x
      rw [← hsvOut, ← (hinv x).2.2 C.output, ← h_eq x]
      exact hev (insertBit i b x)
    have hm : m ≤ res.2.length := h_sub res.2.length ⟨C', hC', Nat.le_refl _, hev'⟩
    have hszC : C.gates.length ≤ t := hsz
    omega

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn3) rows

def c_Kw_0 : List Nat := [
0x400000000000000000000000000000000000000000000000000000000000000000000000000036000000006b83580cc000000000000000000000000000000000000000000000035400000000003500ca00000000000000d300003480c806300c80001a20620130184000097030011c12c05f006803c018006001000400e005,
0x40000000000000000000000038013c0df04e800000000000000000000000000000000000000000000000000000000000000000000000000000027000004a01a80000000000000000000000000000000009b04d000003400002480000d003400f81200000de06e826413006701980001b80db06d03640000000000000000000,
0x40000000000000000000000000004002702783a81d20a0035800000003800a81a81d00e704f8398000037000039406c04e026813009600000000001c80e307101a40000000000000000000000000000000000000000000e1000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d80a200003b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000720ec05080001d60000000000000000,
0x40000f905482a000000000000000000000000000000000000000000000000000000000a707c03dc000000000000000000000003d81ea0f407983c81e20f005301b80000a505203bc14600000003b80da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000041c0001060000000000105039841015e1030810000000101000000020000000002b80e407105681c01fe00005600f005206f05580ec00002800000e80a00aa07f00001fa0fc07d83e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000b500700002240b405982c822200008802c421e10e08682c000000000000000000000000000000000086000000000000000000000000000000000000000000000000000000000000000000000000000000000000010b085000000000000004240a20740000000210000000000000000000000000000000000000000000,
0x4000000000000000000000001dc236000000046800000008c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046022e000000000022c00000000000000000000000000000000000000007603a82e40000000000454000000011006c04211405c02dc16c113,
0x40000bb03e048c07c00903d82e80f4000029814800003d00001e400000000001e024400000e0000000121090047c23c11d000000000000000000000000000000000238000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000012c0000000000000000000000000000002f400007e095800000012a000000000000000000000000000000000000000000000000000000000000001290000000000000000000000000000004a000007d093800000000000004980000000000000000000000000017802a000015024a124,
0x40000000000000000000000000000002b040800000012f06002fc0b212e01182000b000000e800025a0be000010408000000001fc0ae056000000000003f0000154000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d000008304104cc000000099000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c400005a09800000000000608000000000,
0x4000025000000000013c09d8000000000000000000000000000000000000000044000000000021810a000000000002013a00004e403c042000000005a00000003080000000000020058084000000000002409c04dc26c000000000000000000000000000000000000000000000000000013500000000000000000000000000,
0x400013e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021c00000000004f41860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000005300000000000000000000000000000000000000000000000000000000000000052c00000000000000000000000000294000000000018a1490a4000028e146000000028a1440a185082820000a0000000001206204fc000000000000000000000000000000000000000000000,
0x419608a065057c19215e0ae800000000000000002b815b044805000008800c017005e0c8063816c18c04300b85682b202e0ac055c2ac00000005542a81530a90000000151002000c02c150000002c29e14e0000000000000000000000000000000000000000a68000000000000000000000000000000000000000000000000,
0x40001740b985c80001710b805bc00016e0b68000000032068033c00000000982480bc0460228000000091048023c08800000000002d805d0b585a8000000000000000000000000280621690b4059c2cc000000000000000000005942c816300005882c20000b000000000000000000000000018033819a0cc047023411808b,
0x21770bb0254000000000000000000000000000000000000000000000000000000000000000002ea0940000000000000000000000000000000000000000000000000000000000000000004980000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42924be0bc000058617e06212f82f000016085f428a4be0bc000057c17c0ab977c2ee00010185ec2ac5df0bb800027617a0aa977c2ee00003585e429c5df0bb800097c1780a392e828025c00412f42900060050a3825a4bf06215e805a0380a80b002725ac0ac01a82a84b30a092d42844b70a192e42884c10a30000bbe177,
0x42c41330b004c42be44f08804e40b413702115e805a06900891b02f02c30bf01ac2f213b0bd0af82f85df0bb8b743040002d687dc30605e0fe847c3f611e0fc84743ee11c10083183fe0c52bd00b440617b00016b48d81780a692f82f000016e86082984be0bc00005b21810a592f82f000016786002944be0bc000058e17f,
0x402246c0bc07dc3061f90c204ec2f42c10be81ac2f22be0be177c2ee2dd0c10000b5a1fb0c2802c26209e097811071000f03600000ce00709a858c26616122782c427205a09b8108af402d03480448d81780fb860c27617a16085f40d617915f05f0bbe17716e86080005ad0fc861002038b03501b000012e005819c00e135,
0x401613507384cc0ba13102284bc08838800781b0000067003913c1661fc02f07ec30a1f90c207dc30606900891b02f01ff06284dc08420106304e40b457a01684ec2f42c10be81ac2f22be0be080c2f62dd0c10000b5a18600584cc1cc13102284bc08838800781b000006700384d42c844f05904e40b413702115e805a069,
0x4000139082071c310005081832820215e07f85741fa15c083860cb5a18600000e82081c50c3803039610e0e4843438e10c0e282bc39e184000073087417b02f07fc0601fd0b407ec2ce1f90b307dc2ca1380b5080c2f65df0bb96b430c00010006142a65ad0c3000039e1840a916b430c000083860c2a25ad0c30000072178,
0x483e06e01d80c451c0371c4003c52001f1c500400d8009083860c0721782d68618bbe177100061458617e16085f400013908207243120591ae80d006c00607e001406a01c08182282020c907f832084a10220f82a807603114700dc71000f14a00e071c0240360024072178083860cb5a1862ef85dc40018516385fc58217d,
0x403c3580150d5804403600300d403810304610840e041f01407280181c90c4871c3101c50c3873402c1050ac80ec06228e01b8e2001e29000f8e2802006c004841c3060390bc16b430c1cf0c2177c2ee2000c28b0c2fc2c10be800027257b0c500141fa01907f80786b002a1ab008806c00601a807020608b08082248420ac,
0x41720d1009833c02e0cd0170fbc1e43ec036801c02a0d30010000af425f12d097032618d00706641f819707d86541f419307c80003344080c6062026e0120360024af618a2ef85dc40018500007f82721cc0c580303960cd0e4833038e0cb0e282342081692d6861839e18400004d83fc57a0e6062000a0fd00c84040660ff,
0x40d628e01b80ec0623960430e2001e06c004841c3060390bc16b430c2cf0c00b042fa5df0bb880030a0000e690788581390c880383320f50cb83d000019a0c906507de19003d800831c32700c000000c19212f897019618f00200140f200902e0c900c00000030970324002065863807832304a80200080ca000800c174005,
0x42423250128c8c08c00700400004b825b002033432808014881d48400ad22982104bc04e100061458617e000073406e06709b8e2c32600b09781a826e01209a824426605d098811471401009d85e858617e00004e03f01fa0fe07f80da19200283f413810303384040660ff00f0d9010435601100d800c03500e041405e29c,
0x40044080c6066c00657b005001c01037203400ec0861c501d107c07613b0bd0b743042be0be01ac2f22000c280e42f02c10be80004b81cd09c03f451e19600083441b60cf06d032c1b0000069033068018e00083441a00cf0308c9007a008002032c31c0d300115ec01400700400004b80040660648004195002002407a003,
0x457c17c000097027044e06600080d2197000832c0300d1009833c02e326014864832a008002000c0a83400c7033432825f0130e2c32600501f09e40d825a01a84d801613502684cc09813102584bc0943a509f0e1805606600001b432446c00d8aa826e03600301a42701ff08987f416e1fb05b07e416a03500e11400420d3,
0x433200b09b81a425e04409a824426605d098811471000f09d85e858217d00009702701f60fc07e83f806d0cc0004196018068804c19e01719300a4324195004001000a03e12f80984f206c09b002c26a04d099813026204b097812874a0c31c5821470c0c1069800881018c0cd800caf600a003802027617a16e860858617e,
0x42321fb08a87e4228067003917c23445708b114c0e844f0068a742622950600a4417e28d02b07dc224034003114403403702b8a3c32c03b0218dc80d036504e0d7406835900c8d5808e355019034c0044080c6066c00657b005001c0101c501d107c07613b0bd080030a2dd0c10af82f806b0bc80e42f000012e07342700fd,
0x458617e000097026e0690cb8004196018068804c19e01719300a432419500400100060541a006381a600200280f881018c0cd800caf600a003802000025c12f09e019819602a000832e3400c7033432800501f096806a27908790ec26c1360058aac03613502684cc09813102584bc09446d0088e1818206800001b43301fd,
0x400025c12d801432c00e0cc829032e0a30ca83b800019a0c90fac32800e0cc829032e0a30ca816c7d407800480f40081940c980b864a02519181183360032bd802800e00800009704b60cd0c6001000605400480f46800d9192809419819600280f84f206c12f809874a0c31c5821481018c0cd800caf600a00380205ba182,
0x400025c09b8734336005081826020209707f81986a805601a001820a02f083860c0721782d6861800028d0e683f006c03a0cd01dc7d619400106543360032bd802800e008066863000a19600009704b61920cc00041a2096067817c6440781f5865032606d06581807da0b919281e41a60020cd800caf600a003802019a18c,
0x484e10621184001fa19909c802451800d227001c4c212519403484ca12819603504da12b19a035c71402612f00a401000400286580060771f5828864e01806500041a6002067805c19a18c068804caf600a003802032419812d00d470c02b03300000da00f1c481a40d2197083860c0d617916085f457c17c1000614bbe177,
0x40721780000a3452029414e07300741c40ce00303960730e482b838e06f216820484a12f210820039e1840000a4052829c0e6071006e199002840413a10304d83fc0920fd01a0d9026635c098041419c1070c1800001229414e00ec326005081824020208f07f823820a0ce01d06683961090e4841438e0ff01b864c85e10a,
0x47d60a20c9066000a196066863051800d12d00d489c0071c300ac0cc000034865c0da00f1c481a41a60022bd802800e008100061459e18016385fc58617e15f05f00d617916085f400025c09b867030e10504687103385ad0c3000052029414e073051a03a0cc80303960390e4813c38e0a920e01f806800601b866439e184,
0x432600b09a83b02660ea098827c25e0e51cb84f071e13b1c5821471201d09d85e859e18016385fc58617e16085f400013609c01a431819901d864c39a19b14e81d852a11714881d48be0c222b84e88a60841cb028471c0eb1c500984d40bc131049c4bc029199819465606419380600100040650004006077068804c19e017,
0x40c432401e8c9c17600012e097c3240090c9865800013609c063000006d007819c05638904f0e1c09613000584d41d213307404bc0d438a0c981a431813b0bd0af82f82c10be81ac2f200009b04e032c00b09a813426604c097812870c02b03300000da010098827c0d218c09d85e857c17c03585e458617e00004d827038a,
0x43360032bd80284d4050216064483e03b0e6062c3fe03009c063026e19c065863c00800400380200121930018654bbe17700009704be2630c9065032e1900ca829c7dc0ba1fd04a43360032bd802800e008135014085819120f80ec39818b0ff80c027018c09b8670bbe17700009704be192001865432a00503c800c0f60cd,
0x484002a1ae80d06b20190698008af600a003802052001f1c500405280381c700904b60270e6062c3fe03020e80fc51a0361c380b00d800909c063026e19c2ef85dc40018515f05f058e17f16185f800025c01b83f432200e0cb82a03320a61fd01f47e407c19983546560d306600041a20d1067818c64c0531f786401a6002,
0x43385df0bb880030a00012e062c00a10501783f432210303384040660ff00f0d5804403600300d403841f01d87303161ff0180a3806e38800781b00121380c604dc3381070c196b430c0390bc177c2ee2000c28b042fa00012e00e831a001066816c1a2088067821c328197004864c19618f0c986344c407212f01c4848059,
0x44bc26213509e432419300706641e019707780003341920ca0fb4322004002848c00605100485ac64c06219280944b818b00000184bc194066863c08c0cc0008c880780cb02e0020008005092000c0a40d1044033c10e3ee0798fb414a00700a834c00425c0c58000af425a12f064832a18d01880e831a06c00484e0318137,
0x43260c700481541940011a006381a2013067805c19a02e0c9064c4f00b013584204c610412f82b44b602721d02bc85a10721284048420fe20e83f41a60022bd80580001cd0e2863c01c19907c065c1ee3fb0950fcc24c004002000c0a43ed0c880240aa3400c7033431e1950c6801c02a0d3001066c00625c0c58000af425a,
0x4076198000019c05638701a81b43241fd05987ec1641f9058913816828c05e8d541b81ff010114403428f05f0d5809006900e8e200281360cb04e432a06b0bc8af82f82000c289703162c10be800007610512d065c06206c004977c2ee2000c280000761390ca80041960c7068804c19e01706680b81a600200015e8010193,
0x40ac35501900d000c0fc0cd00e42f00000e680e851a0360c7803489c00714684b00cc0001aa03740da01212d065c0d201d1c4005026c19609c86543fe020228806851e0be1ab012020800507e810c206090080823c1fe08e0e382a839206e0e580a083c0ab0e2863c40018515f05f00d617916085f44b818b083860c0001cd,
0x40060510ca821c64e063192818400e0150cd800c32619312e062c00057a004097c19e19907b06503203f203e0fb80a6004002000c0f632b0320c9c03000700a866c0061930c98000af400812f898c19618f0c780dc0fe28f0108a3001a451020913800e41e05580ec3302000c28b042fa2be0be09703160000e68e240ce197,
0x432200302886540b632501283300020d10cd033c3320cb0c7864c326262050097809c0090678e3804838a00801b00000670cb81a403a38800a001c02a0d3001066c00657b00b09703162c70bf8b0c2fc06b0bc8b042fa0000e684dc33600e0cc856c32e15a0ca82203360030c9864c00057a004034433405300200107de190,
0x406e03f01a84b883802721081c44b403c12f82ec01019719301886460462bd805807619814680d870e02c148007c714010036002427019609b866c0721782ef85dc40018516185f857c17c00007343240cd0ce01e87da191002001032a05b0038054336003001814464a02512e062c00057a0c9033401019703d00100083ed,
0x432403706580144bc19f000833c0be0cb04a80001a40cc0680c8c33c001068825819e05f19100f04b602720e80fc06c00601a84d48760b013c815419605c01d866051a0361c380b05540ed1d204fc0d800909c065826e19b1a006381a60022bd805819a19c01c85e0bbe17710006145ba18215f05f00001cd0c9002433a006,
0x485808221201646ca0de1ae81241fc005081826820209907e80646b002a0ca86348420710cd800caf601608280bc076198148007c71401014a00e071c02414e01ac72c08612d809c83a03f14680d870e02c036002427019609b866c656064199819420e1832ef85dc40018515f05f059e18016385fc58617e2d686180001cd,
0x41fe04907e80d07f60a71ae016432819021281c87dc053131863c4bc19f0cd800caf601608280bc07619814a00e071c02414e01ac72c086036002427019609b866c01219d1938060666065083860cbbe177100061459e18016385fcb5a1860000734324037065801434000e0cb82a03320a61fd01f47e407c13501404c4072,
0x407619801a86444b818b01c85e00001cd0c9067c00a0ff024840c13410104c83f403235c0600d6017e10501780ec33029000f8e2802029401c0e3804806c00484e032c1370cd841c3065df0bb880030a2c70bf8b0c2fc5ad0c3000039a0350c8864432a0a500006683243ed0c802086ca09d216814020000513581f420609b,
0x400043a0c880f064619e004064c1a201306680b832419f12d809c83a03f01b001806a19114680d870e02c036002427019609b866c0761980698008af601601c85e057c17c2ef85dc400185000073433800106781841961a019201e800800400181481a219a1f6864001219d066867000e01506980083360032bd805806c006,
0x42e833306b0c9c0c61c501d107c0fe0fd023841409003b02c0d5c0ae28f010914408238800a16b430c1cd0ce073c3081070c1880030a2cf0c00b0c2fc2c10be897031600001b95e8012137033833c3260601928488194001004064c1a2013067805c19a02e0698008af614f0cd83c47d806d12e062c0001930bd85ec39a19c,
0x43fe12013c815419605c03480448d801b155008c68018e069800839a19c0e78610b5a186083860c4b818b100061458217d03585e432617b21d06445ba18200000dcaf40cc00486001121c8006040000a1cb039840c1be1c703790b4102365099108410029d03b0a440ea45f061114c1083960508e2804c26a05e09780520ff,
0x457c17c100061487419116e86080000372bd072c1fe193046072801803b04187241161c7045071419437207196b430c1cd0ce073c308000155840c31c00c0e5823039208b0e3822820400508085d81fe175068000419e19301d816020a04807e811c38a03a1ab815c83e07f14780848a20410330000710014036804826c188,
0x46aa09708000141fe19320f80a083a03903480448d801b08186385540230e686700d617912e062c57c17c100061420e18321d06445ba18200000dcaf40fc082072c33001209b06200d80000ff80800ce007228806889e00d147808851a0401ab80786aa06603480448d801b155008c83a03920f80a039a19c03585e44b818b,
0x40cc0fe00284043261c50c381a402246c00d840c31c2aa01181ac2f225c0c58af82f82000c287343381cf0c216b430c1070c190e83222dd0c1000006e0fc082072807419b00607241121c706487343381cf0c216b430c0000e500e83881010c9804826c18803600003fe020033801c8a201a227803451e02214681006ae033,
0x4af40fd002871c30c00c0e583343920cc0e3832c38a08d0e6867039e1842d686180001050c700142020e207f83846e608301d066c3961980818638554023083860c87419100000dcaf40fc082064c02406c00007fc040067003914403444f00684d832c28f0110a340801390c4907c0dc41d02787200181c70640d5c03c355,
0x41260cd0490dc80d035900c8d540643ed0c80fac3280fc0c9866c0060d3001001c02a06900891b00362aa01181ac2f22be0be064c2f62000c2841431c1cd0ce073c30825c0c590e83222dd0c1000006e1ca2bd066001c1990b9065c2de1950b6866c0060ca000834c0040cd04903441280cf049864c2f61050c70734338000,
0x432200001b862800657b0c0000033618900115ec30000006986183181390c504dc0840002bd860002406c00007fc170067003897831a45303a113c01a19400704d832c2910150a340801990b9865c2e01390c4908415841d02787200181c70c3096c0f0004002071430e3230cf03280020090c000ec10600302903441280cf,
0x403e12f02204d412213302e84c408a38a00801b00001f708c019c00e1fd05b87ec16c1f905a91780ec45303a113c01a4500108a701022910150a3408028e02b90b00e6421038107407235900c8d5808e35501907283300fc0c981a402246c00d8aa804613b0bd0b0c2fc06b0bc8af82f82000c295ec3001050c70b7430443a,
0x43001cd0ce0af82f82000c280003960350c0804826c18803600000d213d0ff80800ce007234046c8a201a227803454c134147807051a05601a00180760431b703806aa03221b042c38a03a20f80a0af61800e686700d617916c86044b818b15f05f040018501c85e006e18a000072c1fa17a05c097809c1fe0c904d8016139,
0x402810200284d832c10104783fc11c1390ca80e800c0350c083f42f41c9057071c0de42508190840e02be0be01ac2f22c10be880030a25c0c5841431c1070c180e42f00370c5000039618200001a403a06d0090e200281360c407fc040067003914403444f0068a3c03828d03f107407241f01401ac2f22c10be897031657b,
0x43321710cb85b839a19c0828638af61800cd862432617b00003f41961c50bf000419618f067866419a19706886684c40a012f01380120cf1c700907140100698618af61800c985ec58e17f16185f800013703685e822225b07207f802438701601b0000067020914004244e05a0a380b028c05e81a403a3570338d54130388,
0x407217801d85ec0000340bf861c20a18e01d85ec0001c50bf05f81940010e2010c1a2094067824c19a09207e001420203307f80786ac05814780848a204103300000da17a034807471001409b065827219508182401a61862bd860020a18e0e6867020e183100061458217d03585e44b818b0e5860800003b0bd803832a16c,
0x42f01880e68670af618009b85e00001fe0bd065826e17800004e02f200003480740da17a1c400500d617903385ec58217d12e062c0001370bc001c57c17c22785e00000670bd803440018514685ec00044f0bc01f806817f20e85e000028d0bd803039204f0e382a439a19c0e5860838a17e0e7861000041d0bc001806e18a,
0x1018177c2ee1fe0bd04e02f2000]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 2) (rowVec 5 3) (by decide) (by decide)
    (rowVec 4 1) (rowVec 4 0) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 4) (rowVec 6 5) (by decide) (by decide)
    (rowVec 5 3) (rowVec 5 0) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 8) (rowVec 7 9) (by decide) (by decide)
    (rowVec 6 5) (rowVec 6 0) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [1, 2], Gate.mk GateOp.or [3, 6], Gate.mk GateOp.or [0, 7], Gate.mk GateOp.or [5, 8], Gate.mk GateOp.or [4, 10], Gate.mk GateOp.and [9, 11], Gate.mk GateOp.not [12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97037__k7

theorem PEqualNP.Outside.V_meta_97037__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334440654591915542993625911497130495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1334440654591915542993625911497130495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97037__k7.upper, PEqualNP.Outside.V_meta_97037__k7.lower_0⟩
