-- BOTH:
module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S06

/- TEXT:
.. _sequences_and_convergence:

수열과 수렴
------------

이제 실제 수학을 다룰 만큼 충분한 기술을 익혔습니다.
Lean에서는 실수열 :math:`s_0, s_1, s_2, \ldots`\ 를
함수 ``s : ℕ → ℝ``\ 로 나타낼 수 있습니다.
모든 실수 :math:`\varepsilon > 0`\ 에 대해 어떤 지점 이후로는
수열의 값이 항상 :math:`a`\ 와 :math:`\varepsilon`\ 보다 가까이 있으면,
이 수열이 :math:`a`\ 로 *수렴(converge)*\ 한다고 합니다.
좀 더 엄밀하게 말하면, 어떤 자연수 :math:`N`\ 이 존재하여
:math:`n \ge N`\ 인 모든 :math:`n`\ 에 대하여 :math:`| s_n - a | < \varepsilon`\ 이 성립한다는 뜻입니다.
Lean에서는 이를 다음과 같이 쓸 수 있습니다.
BOTH: -/
-- QUOTE:
def ConvergesTo (s : ℕ → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε
-- QUOTE.

/- TEXT:
여기서 ``∀ ε > 0, ...``\ 와 ``∀ n ≥ N, ...``\ 는
각각 ``∀ ε, ε > 0 → ...``\ 와 ``∀ n, n ≥ N →  ...``\ 를 줄여 쓴 표기입니다.
또한 ``ε > 0``\ 과 ``n ≥ N``\ 은 각각 ``0 < ε``\ 과 ``N ≤ n``\ 으로 정의되어 있다는 점도 기억해 두세요.

.. index:: extensionality, ext, tactics ; ext

이 절에서는 수렴의 몇 가지 성질을 증명합니다.
먼저 등식을 다룰 때 유용한 전술(tactic) 세 가지를 살펴보겠습니다.
처음 소개할 ``ext`` 전술은 두 함수가 같음을 증명할 때 사용할 수 있습니다.
실변수 함수 :math:`f(x) = x + 1`\ 과 :math:`g(x) = 1 + x`\ 를 생각해 봅시다.
두 함수는 모든 입력값 :math:`x`\ 에 대해 같은 출력값을 가지므로 :math:`f = g`\ 임을 쉽게 알 수 있습니다.
``ext``\ 를 사용하면 이처럼 모든 입력값에 대해 출력값이 서로 같음을 확인하여
두 함수가 같은 함수임을 보일 수 있습니다.
TEXT. -/
-- QUOTE:
example : (fun x y : ℝ ↦ (x + y) ^ 2) = fun x y : ℝ ↦ x ^ 2 + 2 * x * y + y ^ 2 := by
  ext
  ring
-- QUOTE.

/- TEXT:
.. index:: congr, tactics ; congr

나중에 보겠지만 ``ext``\ 는 사실 더 일반적인 상황에서도 쓸 수 있고,
새로 도입되는 변수의 이름을 직접 지정할 수도 있습니다.
예를 들어 위 증명에서 ``ext``\ 를 ``ext u v``\ 로 바꿔 보세요.
두 번째인 ``congr`` 전술은 두 식에서 서로 다른 부분을 맞춰서
두 식 사이의 등식을 증명할 수 있게 해 줍니다.
TEXT. -/
-- QUOTE:
example (a b : ℝ) : |a| = |a - b + b| := by
  congr
  ring
-- QUOTE.

/- TEXT:
여기서 ``congr`` 전술은 양변의 ``abs``\ 를 벗겨 내고,
``a = a - b + b``\ 를 증명하는 일만 남깁니다.

.. index:: convert, tactics ; convert

마지막으로 ``convert`` 전술은 정리의 결론이 증명 목표와 정확히 일치하지 않을 때
그 정리를 목표에 적용하는 데 씁니다.
예를 들어 ``1 < a``\ 로부터 ``a < a * a``\ 를 증명하고 싶다고 합시다.
라이브러리의 정리 ``mul_lt_mul_iff_left₀``\ 를 쓰면 ``1 * a < a * a``\ 를 증명할 수 있습니다.
따라서 목표를 이와 같이 바꿔 쓴 후 증명하는 방법을 생각해 볼 수 있습니다.
``convert`` 전술은 이처럼 목표를 다시 쓰는 대신 정리를 있는 그대로 적용할 수 있게 해 줍니다.
그러면 목표와 정리의 결론에서 서로 다른 부분이 같다는 등식만 증명하면 됩니다.
이 예제에서는 ``a = 1 * a``\ 가 그 등식입니다.
변형인 `convert!`\ 는 이렇게 남은 목표를 자동으로 닫으려 할 때
정의된 이름을 그 정의 내용으로 더 많이 펼쳐서(unfold) 비교합니다.
그래서 정의를 풀어 보면 자명한 목표는 `convert!`\ 가 알아서 처리해 줍니다.
TEXT. -/
-- QUOTE:
example {a : ℝ} (h : 1 < a) : a < a * a := by
  convert! (mul_lt_mul_iff_left₀ _).2 h
  · rw [one_mul]
  exact lt_trans zero_lt_one h
-- QUOTE.

/- TEXT:
이 예제에서는 유용한 요령을 하나 더 볼 수 있습니다.
밑줄이 들어간 식을 적용했는데 Lean이 그 자리를 자동으로 채우지 못하면,
그 부분은 새로운 증명 목표로 남습니다.

다음은 모든 상수열 :math:`a, a, a, \ldots`\ 가 수렴함을 보입니다.
BOTH: -/
-- QUOTE:
theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _x : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  rw [sub_self, abs_zero]
  apply εpos
-- QUOTE.

/- TEXT:
.. TODO: reference to the simplifier

Lean에는 ``simp``\ 라는 전술이 있어서, ``rw [sub_self, abs_zero]``\ 같은 단계를
직접 수행하는 수고를 덜어 줄 때가 많습니다.
이 전술은 곧 자세히 설명하겠습니다.

조금 더 흥미로운 정리로, ``s``\ 가 ``a``\ 로 수렴하고 ``t``\ 가 ``b``\ 로 수렴하면
``fun n ↦ s n + t n``\ 이 ``a + b``\ 로 수렴함을 보여 봅시다.
형식적인 증명을 쓰기 전에 종이와 펜으로 하는 증명을 먼저 분명히 떠올려 두면 도움이 됩니다.
``0``\ 보다 큰 ``ε``\ 이 주어졌을 때, 가정을 이용해
그 이후로는 ``s``\ 가 ``a``\ 와 ``ε / 2``\ 보다 가까운 ``Ns``\ 와,
그 이후로는 ``t``\ 가 ``b``\ 와 ``ε / 2``\ 보다 가까운 ``Nt``\ 를 얻는 것이 핵심입니다.
그러면 ``n``\ 이 ``Ns``\ 와 ``Nt`` 중 큰 값 이상일 때마다
수열 ``fun n ↦ s n + t n``\ 은 ``a + b``\ 와 ``ε``\ 보다 가까워야 합니다.
다음 예제는 이 전략을 구현하기 시작합니다.
나머지를 완성해 보세요.
TEXT. -/
-- QUOTE:
theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- 이 줄은 없어도 되지만, 증명 목표를 조금 깔끔하게 정리해 줍니다.
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem convergesTo_addαα {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt
  intro n hn
  have ngeNs : n ≥ Ns := le_of_max_le_left hn
  have ngeNt : n ≥ Nt := le_of_max_le_right hn
  calc
    |s n + t n - (a + b)| = |s n - a + (t n - b)| := by
      congr
      ring
    _ ≤ |s n - a| + |t n - b| := (abs_add_le _ _)
    _ < ε / 2 + ε / 2 := (add_lt_add (hs n ngeNs) (ht n ngeNt))
    _ = ε := by norm_num

/- TEXT:
힌트를 드리자면 ``le_of_max_le_left``\ 와 ``le_of_max_le_right``\ 를 쓸 수 있고,
``norm_num``\ 으로 ``ε / 2 + ε / 2 = ε``\ 를 증명할 수 있습니다.
또한 ``congr`` 전술로 ``|s n + t n - (a + b)|``\ 가
``|(s n - a) + (t n - b)|,``\ 와 같음을 보이면
삼각부등식을 쓸 수 있으므로 도움이 됩니다.
변수 ``s``, ``t``, ``a``, ``b``\ 는 모두 가정으로부터 추론할 수 있으므로
암시적 인수로 표시했다는 점도 눈여겨보세요.

덧셈 대신 곱셈으로 서술된 정리를 증명하는 것은 좀 더 까다롭습니다.
따라서 먼저 유용한 보조 명제들을 증명하겠습니다.
다음 증명도 완성해 보세요.
``s``\ 가 ``a``\ 로 수렴하면 ``fun n ↦ c * s n``\ 이 ``c * a``\ 로 수렴함을 보이는 증명입니다.
이 경우는 ``c``\ 가 0인지 아닌지로 나누어 생각하면 도움이 됩니다.
아래에서 ``c``\ 가 0인 경우는 이미 처리해 두었으니,
``c``\ 가 0이 아니라는 가정을 추가로 두고 결과를 증명해 보세요.
TEXT. -/
-- QUOTE:
theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) :
    ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring
  have acpos : 0 < |c| := abs_pos.mpr h
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem convergesTo_mul_constαα {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) :
    ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring
  have acpos : 0 < |c| := abs_pos.mpr h
  intro ε εpos
  dsimp
  have εcpos : 0 < ε / |c| := by apply div_pos εpos acpos
  rcases cs (ε / |c|) εcpos with ⟨Ns, hs⟩
  use Ns
  intro n ngt
  calc
    |c * s n - c * a| = |c| * |s n - a| := by rw [← abs_mul, mul_sub]
    _ < |c| * (ε / |c|) := (mul_lt_mul_of_pos_left (hs n ngt) acpos)
    _ = ε := mul_div_cancel₀ _ (ne_of_lt acpos).symm

/- TEXT:
다음 정리는 그 자체로도 흥미롭습니다.
수렴하는 수열은 어떤 지점 이후로 절댓값이 유계라는 정리입니다.
앞부분은 써 두었으니 나머지를 완성해 보세요.
TEXT. -/
-- QUOTE:
theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem exists_abs_le_of_convergesToαα {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1
  intro n ngt
  calc
    |s n| = |s n - a + a| := by
      congr
      abel
    _ ≤ |s n - a| + |a| := (abs_add_le _ _)
    _ < |a| + 1 := by linarith [h n ngt]

/- TEXT:
사실 이 정리는 모든 ``n``\ 에 대해 성립하는 상계 ``b``\ 가 존재한다는
더 강한 형태로 바꿀 수 있습니다.
하지만 지금 목적에는 이 형태로 충분하고,
이 절의 마지막에서 이 정리가 더 일반적인 상황에서도 성립함을 보게 됩니다.

다음 보조정리는 곱셈 정리를 위한 보조 결과입니다.
``s``\ 가 ``a``\ 로 수렴하고 ``t``\ 가 ``0``\ 으로 수렴하면
``fun n ↦ s n * t n``\ 이 ``0``\ 으로 수렴함을 증명합니다.
이를 위해 앞의 정리를 이용해, 어떤 지점 ``N₀`` 이후로 ``|s n| < B``\ 를 만족하는 ``B``,
즉 ``N₀`` 이후 ``s``\ 의 절댓값의 상계 ``B``\ 를 찾습니다.
아래에 적어 둔 전략을 이해하고 증명을 완성해 보세요.
TEXT. -/
-- QUOTE:
theorem aux {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
    ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩
  sorry
-- QUOTE.

-- SOLUTIONS:
theorem auxαα {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
    ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩
  use max N₀ N₁
  intro n ngt
  have ngeN₀ : n ≥ N₀ := le_of_max_le_left ngt
  have ngeN₁ : n ≥ N₁ := le_of_max_le_right ngt
  calc
    |s n * t n - 0| = |s n| * |t n - 0| := by rw [sub_zero, abs_mul, sub_zero]
    _ < B * (ε / B) := (mul_lt_mul'' (h₀ n ngeN₀) (h₁ n ngeN₁) (abs_nonneg _) (abs_nonneg _))
    _ = ε := mul_div_cancel₀ _ (ne_of_lt Bpos).symm

/- TEXT:
여기까지 왔다면 축하합니다!
이제 목표한 정리가 눈앞에 있습니다.
다음 증명으로 마무리합니다.
TEXT. -/
-- QUOTE:
-- BOTH:
theorem convergesTo_mul {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n * t n) (a * b) := by
  have h₁ : ConvergesTo (fun n ↦ s n * (t n + -b)) 0 := by
    apply aux cs
    convert convergesTo_add ct (convergesTo_const (-b))
    ring
  have := convergesTo_add h₁ (convergesTo_mul_const b cs)
  convert convergesTo_add h₁ (convergesTo_mul_const b cs) using 1
  · ext; ring
  ring
-- QUOTE.

/- TEXT:
또 하나의 도전적인 연습문제로, 극한이 유일하다는 다음 증명의 개요를 채워 보세요.
(자신 있다면 증명 개요를 지우고 처음부터 직접 증명해 봐도 좋습니다.)
TEXT. -/
-- QUOTE:
theorem convergesTo_unique {s : ℕ → ℝ} {a b : ℝ}
      (sa : ConvergesTo s a) (sb : ConvergesTo s b) :
    a = b := by
  by_contra abne
  have : |a - b| > 0 := by sorry
  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩
  let N := max Na Nb
  have absa : |s N - a| < ε := by sorry
  have absb : |s N - b| < ε := by sorry
  have : |a - b| < |a - b| := by sorry
  exact lt_irrefl _ this
-- QUOTE.

-- SOLUTIONS:
theorem convergesTo_uniqueαα {s : ℕ → ℝ} {a b : ℝ}
      (sa : ConvergesTo s a) (sb : ConvergesTo s b) :
    a = b := by
  by_contra abne
  have : |a - b| > 0 := by
    apply lt_of_le_of_ne
    · apply abs_nonneg
    intro h''
    apply abne
    apply eq_of_abs_sub_eq_zero h''.symm
  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩
  let N := max Na Nb
  have absa : |s N - a| < ε := by
    apply hNa
    apply le_max_left
  have absb : |s N - b| < ε := by
    apply hNb
    apply le_max_right
  have : |a - b| < |a - b|
  calc
    |a - b| = |(-(s N - a)) + (s N - b)| := by
      congr
      ring
    _ ≤ |(-(s N - a))| + |s N - b| := (abs_add_le _ _)
    _ = |s N - a| + |s N - b| := by rw [abs_neg]
    _ < ε + ε := (add_lt_add absa absb)
    _ = |a - b| := by norm_num [ε]

  exact lt_irrefl _ this

/- TEXT:
이 절은 지금까지의 증명을 일반화할 수 있다는 관찰로 마무리합니다.
예를 들어 자연수에 대해 우리가 사용한 성질은
``min``\ 과 ``max``\ 를 갖춘 부분 순서(partial order) 구조라는 것뿐입니다.
``ℕ``\ 를 모두 임의의 선형 순서(linear order) ``α``\ 로 바꾸어도
모든 것이 그대로 성립하는지 확인해 보세요.
TEXT. -/
section
-- QUOTE:
variable {α : Type*} [LinearOrder α]

def ConvergesTo' (s : α → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε
-- QUOTE.

end

/- TEXT:
:numref:`filters`\ 에서는 Mathlib이 수렴을 훨씬 더 일반적인 틀에서 다루는 방법을 보게 됩니다.
정의역과 공역의 특정한 성질을 추상화할 뿐 아니라,
여러 종류의 수렴 자체도 추상화합니다.
TEXT. -/
