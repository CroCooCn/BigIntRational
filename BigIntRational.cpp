// Single-file arbitrary precision integer and exact rational template.
//
// Designed for programming contests: copy this file (or the two classes) into
// a submission.  The public names are BigInt and Rational.
//
// This is an independent, compact implementation whose API follows the usual
// Boost.Multiprecision cpp_int / rational usage pattern.  It deliberately has
// no Boost dependency, so one source file is sufficient for judges.
//
// Representation and complexity:
// * BigInt stores base 1e9 limbs, least significant limb first.
// * Addition/subtraction are O(n), multiplication is O(n*m), and division is
//   the standard normalized long division, O(n*m).
// * Rational always stores a reduced numerator/positive denominator.  Thus
//   equality is structural and every finite decimal is represented exactly.

/*
#include <algorithm>
#include <cassert>
#include <cctype>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
*/
#include<bits/stdc++.h>
using namespace std;

class BigInt {
    // Base 1e9 is intentional: every limb product plus carry fits safely in
    // uint64_t.  A base near 1e18 overflows ordinary 64-bit multiplication.
    static constexpr uint32_t BASE = 1000000000;
    static constexpr uint32_t BASE_DIGITS = 9;

    // Invariant: a is never empty; a.back() is non-zero unless the number is 0.
    // sign is +1 or -1, and zero always has sign +1.
    std::vector<uint32_t> a{0};
    int sign = 1;

    //remove leading zeros
    void trim() {
        while (a.size() > 1 && a.back() == 0) a.pop_back();
        if (a.size() == 1 && a[0] == 0) sign = 1;
    }

    // Compare magnitudes only.  Keeping this separate prevents sign-related
    // corner cases in subtraction and long division.
    //-1:x<y 0:x=y 1:x>y
    static int abs_compare(const BigInt& x, const BigInt& y) {
        if (x.a.size() != y.a.size()) return x.a.size() < y.a.size() ? -1 : 1;
        for (size_t i = x.a.size(); i-- > 0;) {
            if (x.a[i] != y.a[i]) return x.a[i] < y.a[i] ? -1 : 1;
        }
        return 0;
    }

    // Precondition: |*this| >= |v|.  This performs magnitude subtraction only.
    void subtract_abs(const BigInt& v) {
        int64_t borrow = 0;
        for (size_t i = 0; i < v.a.size() || borrow; ++i) {
            int64_t cur = static_cast<int64_t>(a[i]) -
                          (i < v.a.size() ? v.a[i] : 0) - borrow;
            borrow = cur < 0;
            if (borrow) cur += BASE;
            a[i] = static_cast<uint32_t>(cur);
        }
        trim();
    }

    BigInt& multiply_uint(uint32_t v) {
        if (v == 0 || is_zero()) {
            a.assign(1, 0); sign = 1; return *this;
        }
        uint64_t carry = 0;
        for (uint32_t& x : a) {
            uint64_t cur = carry + static_cast<uint64_t>(x) * v;
            x = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        if (carry) a.push_back(static_cast<uint32_t>(carry));
        return *this;
    }

    // A 32-bit binary word is used by the bitwise operators.  Although the
    // decimal base is 1e9, these intermediates still fit in uint64_t:
    // (2^32 - 1) * 1e9 + (1e9 - 1) < 2^64.
    BigInt& multiply_uint64(uint64_t v) {
        if (v == 0 || is_zero()) {
            a.assign(1, 0); sign = 1; return *this;
        }
        uint64_t carry = 0;
        for (uint32_t& x : a) {
            uint64_t cur = carry + static_cast<uint64_t>(x) * v;
            x = static_cast<uint32_t>(cur % BASE);
            carry = cur / BASE;
        }
        while (carry) {
            a.push_back(static_cast<uint32_t>(carry % BASE));
            carry /= BASE;
        }
        return *this;
    }

    // Divide a non-negative magnitude by a machine word; return the remainder.
    uint32_t divide_uint(uint32_t v) {
        uint64_t rem = 0;
        for (size_t i = a.size(); i-- > 0;) {
            uint64_t cur = a[i] + rem * BASE;
            a[i] = static_cast<uint32_t>(cur / v);
            rem = cur % v;
        }
        trim();
        return static_cast<uint32_t>(rem);
    }

    uint64_t divide_uint64(uint64_t v) {
        uint64_t rem = 0;
        for (size_t i = a.size(); i-- > 0;) {
            uint64_t cur = a[i] + rem * BASE;
            a[i] = static_cast<uint32_t>(cur / v);
            rem = cur % v;
        }
        trim();
        return rem;
    }

    static std::vector<uint32_t> unsigned_words(BigInt value) {
        value.sign = 1;
        std::vector<uint32_t> words;
        while (!value.is_zero()) words.push_back(static_cast<uint32_t>(value.divide_uint64(uint64_t(1) << 32)));
        return words;
    }

    static BigInt from_unsigned_words(const std::vector<uint32_t>& words) {
        BigInt result;
        result.a.assign(1, 0);
        for (size_t i = words.size(); i-- > 0;) {
            result.multiply_uint64(uint64_t(1) << 32);
            result += BigInt(static_cast<long long>(words[i]));
        }
        return result;
    }

    static void twos_complement_negate(std::vector<uint32_t>& words) {
        for (uint32_t& word : words) word = ~word;
        uint64_t carry = 1;
        for (uint32_t& word : words) {
            uint64_t sum = static_cast<uint64_t>(word) + carry;
            word = static_cast<uint32_t>(sum);
            carry = sum >> 32;
            if (!carry) break;
        }
    }

    static std::vector<uint32_t> twos_complement_words(const BigInt& value, size_t width) {
        std::vector<uint32_t> words = unsigned_words(value.abs());
        words.resize(width, 0);
        if (value.sign < 0) twos_complement_negate(words);
        return words;
    }

    static BigInt from_twos_complement_words(std::vector<uint32_t> words) {
        if (words.empty()) return BigInt(0);
        const bool negative = (words.back() >> 31) != 0;
        if (negative) twos_complement_negate(words);
        BigInt result = from_unsigned_words(words);
        if (negative && !result.is_zero()) result.sign = -1;
        return result;
    }

public:
    BigInt() = default;
    // This overload makes BigInt(0) unambiguous even though the convenient
    // const char* constructor also accepts a null pointer constant.
    BigInt(int v) { *this = static_cast<long long>(v); }
    BigInt(long long v) { *this = v; }
    BigInt(const std::string& s) { read(s); }
    BigInt(const char* s) { read(std::string(s)); }

    BigInt& operator=(long long v) {
        a.clear(); sign = 1;
        // Avoid negating LLONG_MIN, which is undefined/overflowing.
        uint64_t mag;
        if (v < 0) {
            sign = -1;
            mag = static_cast<uint64_t>(-(v + 1));
            ++mag;
        } else {
            mag = static_cast<uint64_t>(v);
        }
        do { a.push_back(static_cast<uint32_t>(mag % BASE)); mag /= BASE; } while (mag);
        trim();
        return *this;
    }

    void read(const std::string& s) {
        if (s.empty()) throw std::invalid_argument("empty BigInt string");
        size_t pos = 0; int requested_sign = 1;
        if (s[pos] == '+' || s[pos] == '-') requested_sign = s[pos++] == '-' ? -1 : 1;
        if (pos >= s.size()) throw std::invalid_argument("invalid BigInt string");
        a.assign(1, 0);
        for (; pos < s.size(); ++pos) {
            if (!std::isdigit(static_cast<unsigned char>(s[pos])))
                throw std::invalid_argument("invalid BigInt digit");
            multiply_uint(10);
            a[0] += static_cast<uint32_t>(s[pos] - '0');
        }
        sign = requested_sign;
        trim();
    }

    bool is_zero() const { return a.size() == 1 && a[0] == 0; }
    int sgn() const {if(is_zero()) return 0; return sign; }
    BigInt abs() const { BigInt r = *this; r.sign = 1; return r; }

    std::string str() const {
        std::string out = sign < 0 ? "-" : "";
        //leading block occupy the length of itself
        out += std::to_string(a.back());
        for (size_t i = a.size() - 1; i-- > 0; ) {
            //none-leading block occupy exactly BASE_DIGITS digits
            std::string part = std::to_string(a[i]);
            out += std::string(BASE_DIGITS - part.size(), '0') + part;
        }
        return out;
    }

    long double to_long_double() const {
        long double result = 0;
        for (size_t i = a.size(); i-- > 0;) result = result * BASE + a[i];
        return sign < 0 ? -result : result;
    }

    BigInt operator-() const {
        BigInt r = *this;
        if (!r.is_zero()) r.sign = -r.sign;
        return r;
    }

    BigInt& operator+=(const BigInt& v) {
        if (sign == v.sign) {
            uint64_t carry = 0;
            if (a.size() < v.a.size()) a.resize(v.a.size(), 0);
            for (size_t i = 0; i < v.a.size() || carry; ++i) {
                uint64_t cur = carry + a[i] + (i < v.a.size() ? v.a[i] : 0);
                a[i] = static_cast<uint32_t>(cur % BASE);
                carry = cur / BASE;
            }
            if (carry) a.push_back(static_cast<uint32_t>(carry));
        } else {
            int cmp = abs_compare(*this, v);
            if (cmp >= 0) {
                subtract_abs(v);
            } else {
                BigInt tmp = v;
                tmp.subtract_abs(*this);
                *this = std::move(tmp);
            }
        }
        return *this;
    }
    BigInt& operator-=(const BigInt& v) { return *this += -v; }

    //to here 2026年6月23日 21:46:22
    BigInt& operator*=(const BigInt& v) {
        if (is_zero() || v.is_zero()) { a.assign(1, 0); sign = 1; return *this; }
        std::vector<uint64_t> result(a.size() + v.a.size());
        for (size_t i = 0; i < a.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < v.a.size() || carry; ++j) {
                uint64_t cur = result[i + j] + carry +
                    static_cast<uint64_t>(a[i]) * (j < v.a.size() ? v.a[j] : 0);
                result[i + j] = cur % BASE;
                carry = cur / BASE;
            }
        }
        a.resize(result.size());
        for (size_t i = 0; i < a.size(); ++i) a[i] = static_cast<uint32_t>(result[i]);
        sign *= v.sign;
        trim();
        return *this;
    }

    BigInt& operator/=(const BigInt& v) {
        if (v.is_zero()) throw std::domain_error("BigInt division by zero");
        if (is_zero()) return *this;
        int result_sign = sign * v.sign;
        BigInt divisor = v.abs();
        BigInt dividend = abs();
        if (abs_compare(dividend, divisor) < 0) { *this = 0; return *this; }

        // Scaling makes the highest divisor limb large.  Then the two highest
        // dividend limbs give a safe estimate for each quotient limb.
        uint32_t norm = BASE / (static_cast<uint64_t>(divisor.a.back()) + 1);
        dividend.multiply_uint(norm);
        divisor.multiply_uint(norm);
        BigInt quotient;
        quotient.a.assign(dividend.a.size(), 0);
        BigInt rem;
        for (size_t i = dividend.a.size(); i-- > 0;) {
            rem.a.insert(rem.a.begin(), dividend.a[i]);
            rem.trim();
            uint64_t s1 = rem.a.size() <= divisor.a.size() ? 0 : rem.a[divisor.a.size()];
            uint64_t s2 = rem.a.size() <= divisor.a.size() - 1 ? 0 : rem.a[divisor.a.size() - 1];
            uint64_t digit = (BASE * s1 + s2) / divisor.a.back();
            if (digit >= BASE) digit = BASE - 1;
            BigInt probe = divisor;
            probe.multiply_uint(static_cast<uint32_t>(digit));
            while (abs_compare(rem, probe) < 0) {
                --digit;
                probe -= divisor;
            }
            rem -= probe;
            quotient.a[i] = static_cast<uint32_t>(digit);
        }
        quotient.sign = result_sign;
        quotient.trim();
        *this = std::move(quotient);
        return *this;
    }
    BigInt& operator%=(const BigInt& v) {
        BigInt q = *this / v;
        *this -= q * v;
        return *this;
    }

    BigInt& operator<<=(size_t bits) {
        while (bits >= 32) {
            multiply_uint64(uint64_t(1) << 32);
            bits -= 32;
        }
        if (bits) multiply_uint64(uint64_t(1) << bits);
        return *this;
    }

    // This is an arithmetic right shift: negative values round toward minus
    // infinity, matching signed two's-complement right-shift behavior.
    BigInt& operator>>=(size_t bits) {
        if (bits == 0 || is_zero()) return *this;
        const bool negative = sign < 0;
        sign = 1;
        bool discarded = false;
        while (bits >= 32) {
            discarded = divide_uint64(uint64_t(1) << 32) != 0 || discarded;
            bits -= 32;
            if (is_zero()) { bits = 0; break; }
        }
        if (bits) discarded = divide_uint64(uint64_t(1) << bits) != 0 || discarded;
        if (negative && discarded) *this += 1;
        if (negative && !is_zero()) sign = -1;
        return *this;
    }

    BigInt& bitwise_assign(const BigInt& v, char operation) {
        const size_t width = std::max(a.size(), v.a.size()) + 1;
        std::vector<uint32_t> lhs = twos_complement_words(*this, width);
        std::vector<uint32_t> rhs = twos_complement_words(v, width);
        for (size_t i = 0; i < width; ++i) {
            if (operation == '&') lhs[i] &= rhs[i];
            else if (operation == '|') lhs[i] |= rhs[i];
            else lhs[i] ^= rhs[i];
        }
        *this = from_twos_complement_words(std::move(lhs));
        return *this;
    }

    BigInt& operator&=(const BigInt& v) { return bitwise_assign(v, '&'); }
    BigInt& operator|=(const BigInt& v) { return bitwise_assign(v, '|'); }
    BigInt& operator^=(const BigInt& v) { return bitwise_assign(v, '^'); }

    BigInt& operator++() { return *this += 1; }
    BigInt operator++(int) { BigInt old = *this; ++*this; return old; }
    BigInt& operator--() { return *this -= 1; }
    BigInt operator--(int) { BigInt old = *this; --*this; return old; }

    friend bool operator==(const BigInt& x, const BigInt& y) { return x.sign == y.sign && x.a == y.a; }
    friend bool operator!=(const BigInt& x, const BigInt& y) { return !(x == y); }
    friend bool operator<(const BigInt& x, const BigInt& y) {
        if (x.sign != y.sign) return x.sign < y.sign;
        int cmp = abs_compare(x, y);
        return x.sign > 0 ? cmp < 0 : cmp > 0;
    }
    friend bool operator>(const BigInt& x, const BigInt& y) { return y < x; }
    friend bool operator<=(const BigInt& x, const BigInt& y) { return !(y < x); }
    friend bool operator>=(const BigInt& x, const BigInt& y) { return !(x < y); }
    friend BigInt operator+(BigInt x, const BigInt& y) { return x += y; }
    friend BigInt operator-(BigInt x, const BigInt& y) { return x -= y; }
    friend BigInt operator*(BigInt x, const BigInt& y) { return x *= y; }
    friend BigInt operator/(BigInt x, const BigInt& y) { return x /= y; }
    friend BigInt operator%(BigInt x, const BigInt& y) { return x %= y; }
    friend BigInt operator<<(BigInt x, size_t bits) { return x <<= bits; }
    friend BigInt operator>>(BigInt x, size_t bits) { return x >>= bits; }
    friend BigInt operator&(BigInt x, const BigInt& y) { return x &= y; }
    friend BigInt operator|(BigInt x, const BigInt& y) { return x |= y; }
    friend BigInt operator^(BigInt x, const BigInt& y) { return x ^= y; }
    friend std::ostream& operator<<(std::ostream& os, const BigInt& x) { return os << x.str(); }
    friend std::istream& operator>>(std::istream& is, BigInt& x) {
        std::string s;
        if (is >> s) x.read(s);
        return is;
    }
};

inline BigInt gcd(BigInt a, BigInt b) {
    a = a.abs(); b = b.abs();
    while (!b.is_zero()) { a %= b; std::swap(a, b); }
    return a;
}

inline BigInt lcm(const BigInt& a, const BigInt& b) {
    return a.is_zero() || b.is_zero() ? BigInt(0) : (a / gcd(a, b)).abs() * b.abs();
}

class Rational {
    BigInt num_ = 0, den_ = 1;

    template <typename Float>
    void assign_floating(Float value) {
        static_assert(std::is_floating_point<Float>::value, "Float must be a floating-point type");
        if (!std::isfinite(value)) throw std::invalid_argument("Rational cannot represent NaN or infinity");
        if (value == 0) { num_ = 0; den_ = 1; return; }

        const bool negative = std::signbit(value);
        int exponent = 0;
        Float fraction = std::frexp(std::fabs(value), &exponent);

        // Recover the binary significand exactly, then apply its binary
        // exponent.  Therefore Rational(static_cast<double>(r)) round-trips
        // to the same double without relying on decimal formatting.
        BigInt significand = 0;
        constexpr int digits = std::numeric_limits<Float>::digits;
        for (int i = 0; i < digits; ++i) {
            fraction *= 2;
            significand <<= 1;
            if (fraction >= 1) {
                significand += 1;
                fraction -= 1;
            }
        }
        num_ = negative ? -significand : significand;
        den_ = 1;
        const int binary_exponent = exponent - digits;
        if (binary_exponent >= 0) num_ <<= static_cast<size_t>(binary_exponent);
        else den_ <<= static_cast<size_t>(-binary_exponent);
        normalize();
    }

    // Canonical form is vital: it makes comparisons exact and cheap, ensures
    // zero is always 0/1, and avoids negative denominators in output.
    void normalize() {
        if (den_.is_zero()) throw std::domain_error("Rational denominator is zero");
        if (den_.sgn() < 0) { num_ = -num_; den_ = -den_; }
        if (num_.is_zero()) { den_ = 1; return; }
        BigInt g = gcd(num_.abs(), den_);
        num_ /= g;
        den_ /= g;
    }

public:
    Rational() = default;
    Rational(long long x) : num_(x) {}
    Rational(BigInt n) : num_(std::move(n)) {}
    Rational(BigInt n, BigInt d) : num_(std::move(n)), den_(std::move(d)) { normalize(); }
    Rational(const std::string& s) { read(s); }
    Rational(const char* s) { read(std::string(s)); }
    template <typename Float, typename std::enable_if<std::is_floating_point<Float>::value, int>::type = 0>
    Rational(Float value) { assign_floating(value); }

    const BigInt& numerator() const { return num_; }
    const BigInt& denominator() const { return den_; }

    template <typename Float, typename std::enable_if<std::is_floating_point<Float>::value, int>::type = 0>
    Rational& operator=(Float value) { assign_floating(value); return *this; }

    void read(const std::string& s) {
        const size_t slash = s.find('/');
        if (slash != std::string::npos) {
            if (s.find('/', slash + 1) != std::string::npos) throw std::invalid_argument("invalid Rational string");
            num_ = BigInt(s.substr(0, slash)); den_ = BigInt(s.substr(slash + 1)); normalize(); return;
        }
        // A decimal is converted as integer_digits * 10^(-scale), never through
        // double.  For example, "-12.340" becomes -12340/1000 then reduces.
        size_t p = 0; bool neg = false;
        if (p < s.size() && (s[p] == '+' || s[p] == '-')) neg = s[p++] == '-';
        size_t epos = s.find_first_of("eE", p);
        std::string mantissa = s.substr(p, epos == std::string::npos ? std::string::npos : epos - p);
        if (mantissa.empty()) throw std::invalid_argument("invalid decimal");
        int exponent = 0;
        if (epos != std::string::npos) {
            std::string es = s.substr(epos + 1);
            if (es.empty()) throw std::invalid_argument("invalid decimal exponent");
            try { size_t used = 0; exponent = std::stoi(es, &used); if (used != es.size()) throw 0; }
            catch (...) { throw std::invalid_argument("invalid decimal exponent"); }
        }
        size_t dot = mantissa.find('.');
        if (dot != std::string::npos && mantissa.find('.', dot + 1) != std::string::npos) throw std::invalid_argument("invalid decimal");
        std::string digits = dot == std::string::npos ? mantissa : mantissa.substr(0, dot) + mantissa.substr(dot + 1);
        if (digits.empty() || !std::all_of(digits.begin(), digits.end(), [](unsigned char c){ return std::isdigit(c); }))
            throw std::invalid_argument("invalid decimal");
        num_ = BigInt(digits);
        if (neg) num_ = -num_;
        int scale = static_cast<int>(dot == std::string::npos ? 0 : mantissa.size() - dot - 1) - exponent;
        den_ = 1;
        BigInt ten = 10;
        if (scale >= 0) for (int i = 0; i < scale; ++i) den_ *= ten;
        else for (int i = 0; i < -scale; ++i) num_ *= ten;
        normalize();
    }

    std::string str() const { return den_ == 1 ? num_.str() : num_.str() + "/" + den_.str(); }
    explicit operator long double() const { return num_.to_long_double() / den_.to_long_double(); }
    explicit operator double() const { return static_cast<double>(static_cast<long double>(*this)); }
    explicit operator float() const { return static_cast<float>(static_cast<long double>(*this)); }
    Rational operator-() const { return Rational(-num_, den_); }

    Rational& operator+=(const Rational& v) {
        // Cancel common denominator factors before forming the numerator.  This
        // is mathematically equivalent to cross multiplication but usually
        // prevents intermediate values from becoming unnecessarily huge.
        BigInt g = gcd(den_, v.den_);
        num_ = num_ * (v.den_ / g) + v.num_ * (den_ / g);
        den_ = (den_ / g) * v.den_;
        normalize();
        return *this;
    }
    Rational& operator-=(const Rational& v) { return *this += -v; }
    Rational& operator*=(const Rational& v) {
        BigInt g1 = gcd(num_.abs(), v.den_);
        BigInt g2 = gcd(v.num_.abs(), den_);
        num_ = (num_ / g1) * (v.num_ / g2);
        den_ = (den_ / g2) * (v.den_ / g1);
        return *this; // Cross-cancellation already preserves canonical form.
    }
    Rational& operator/=(const Rational& v) {
        if (v.num_.is_zero()) throw std::domain_error("Rational division by zero");
        return *this *= Rational(v.den_, v.num_);
    }
    Rational& operator++() { return *this += 1; }
    Rational& operator--() { return *this -= 1; }

    friend Rational operator+(Rational x, const Rational& y) { return x += y; }
    friend Rational operator-(Rational x, const Rational& y) { return x -= y; }
    friend Rational operator*(Rational x, const Rational& y) { return x *= y; }
    friend Rational operator/(Rational x, const Rational& y) { return x /= y; }
    friend bool operator==(const Rational& x, const Rational& y) { return x.num_ == y.num_ && x.den_ == y.den_; }
    friend bool operator!=(const Rational& x, const Rational& y) { return !(x == y); }
    friend bool operator<(const Rational& x, const Rational& y) {
        // Denominators are positive.  Cross multiplication is therefore safe
        // and preserves ordering exactly, even for values far beyond 64 bits.
        return x.num_ * y.den_ < y.num_ * x.den_;
    }
    friend bool operator>(const Rational& x, const Rational& y) { return y < x; }
    friend bool operator<=(const Rational& x, const Rational& y) { return !(y < x); }
    friend bool operator>=(const Rational& x, const Rational& y) { return !(x < y); }
    // The stream's normal floating-point formatting applies.  In particular,
    // std::setprecision(), std::fixed, and std::scientific work as expected.
    friend std::ostream& operator<<(std::ostream& os, const Rational& x) {
        return os << static_cast<double>(x);
    }
    friend std::istream& operator>>(std::istream& is, Rational& x) {
        std::string s;
        if (is >> s) x.read(s);
        return is;
    }
};

// Compile with -DBIGINT_RATIONAL_SELF_TEST to run deterministic regression tests.
// Remove this entire block (including main) when pasting the template into a
// contest solution; the classes above require only the listed standard headers.
#ifdef BIGINT_RATIONAL_SELF_TEST
int main() {
    BigInt a("123456789012345678901234567890");
    BigInt b("98765432109876543210");
    assert((a + b).str() == "123456789111111111011111111100");
    assert((a - b).str() == "123456788913580246791358024680");
    assert((BigInt("999999999999999999") * BigInt("999999999999999999")).str() == "999999999999999998000000000000000001");
    assert((a / b).str() == "1249999988");
    assert((a % b).str() == "60185185207253086410");
    assert(gcd(BigInt("6936"), BigInt("6090")) == BigInt(6));
    assert(BigInt("-7") / BigInt(3) == BigInt(-2)); // C++-style truncation toward zero.
    assert((BigInt("12345678901234567890") << 1).str() == "24691357802469135780");
    assert((BigInt("24691357802469135780") >> 1).str() == "12345678901234567890");
    assert((BigInt(12) & BigInt(10)) == BigInt(8));
    assert((BigInt(12) | BigInt(10)) == BigInt(14));
    assert((BigInt(12) ^ BigInt(10)) == BigInt(6));
    assert((BigInt(-5) & BigInt(3)) == BigInt(3));
    assert((BigInt(-5) >> 1) == BigInt(-3));

    assert(Rational("1/6") + Rational("1/3") == Rational("1/2"));
    assert(Rational("-2/4").str() == "-1/2");
    assert((Rational("12345678901234567890/7") * Rational("14/15")).str() == "1646090520164609052");
    assert(Rational("0.125") == Rational("1/8"));
    assert(Rational("1.20e-3").str() == "3/2500");
    assert(Rational("-0.5") < Rational("0"));
    assert((Rational("5/7") / Rational("10/21")).str() == "3/2");
    assert(Rational(0.125) == Rational("1/8"));
    assert(Rational(static_cast<double>(Rational("3/2"))) == Rational("3/2"));
    assert(static_cast<double>(Rational("1/8")) == 0.125);
    std::ostringstream out;
    out << Rational("1/3");
    assert(out.str() == "0.333333");
    out.str(""); out.clear();
    out << std::fixed << std::setprecision(10) << Rational("1/3");
    assert(out.str() == "0.3333333333");
    std::cout << "All BigInt/Rational tests passed.\n";
}
#endif

/*
#ifndef BIGINT_RATIONAL_SELF_TEST
int main() {
    Rational r = 1.34;
    std::cout<<r<<"\n";
    BigInt a=333;
    BigInt b=a;
    std::cout<<b<<"\n";
    return 0;
}
#endif
*/

// Optional contest-template shorthand.  Keep this after the implementation:
// the preprocessor replaces every later `int` token with BigInt.
#define int BigInt
#define rat Rational
signed main() {
    return 0;
}