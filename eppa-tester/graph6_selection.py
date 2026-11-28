"""Exact graph6 restriction, without constructing Python graph objects."""


class Graph6Selection:
    __slots__ = ('order', '_payload', '_offsets')

    def __init__(self, code):
        if not isinstance(code, str):
            raise ValueError('graph6 must be a string')
        raw = code.encode('ascii')
        if not raw or min(raw) < 63 or max(raw) > 126:
            raise ValueError('invalid graph6 characters')
        n = raw[0] - 63
        start = 1
        if n == 63:
            if len(raw) < 4 or raw[1] == 126:
                raise ValueError('unsupported graph6 header')
            n = ((raw[1] - 63) << 12) | ((raw[2] - 63) << 6) | (raw[3] - 63)
            start = 4
            if n < 63:
                raise ValueError('noncanonical graph6 header')
        if not 1 <= n <= 128:
            raise ValueError('unsupported graph order')
        bits = n * (n - 1) // 2
        if len(raw) != start + (bits + 5) // 6:
            raise ValueError('incorrect graph6 payload length')
        if bits % 6 and (raw[-1] - 63) & ((1 << (6 - bits % 6)) - 1):
            raise ValueError('nonzero graph6 padding')
        self.order = n
        self._payload = bytes(x - 63 for x in raw[start:])
        self._offsets = tuple(j * (j - 1) // 2 for j in range(n))

    def induced(self, selection):
        """Encode the selected induced graph, using increasing host labels."""
        k = len(selection)
        if not k or any(type(v) is not int or not 0 <= v < self.order for v in selection):
            raise ValueError('invalid selected vertices')
        if any(a >= b for a, b in zip(selection, selection[1:])):
            raise ValueError('selection is not strictly increasing')
        if k < 63:
            out = bytearray((k + 63,))
        else:
            out = bytearray((126, 63 + (k >> 12), 63 + ((k >> 6) & 63), 63 + (k & 63)))
        payload = self._payload
        offsets = self._offsets
        value = used = 0
        for j, v in enumerate(selection):
            base = offsets[v]
            for i in range(j):
                index = base + selection[i]
                value = (value << 1) | ((payload[index // 6] >> (5 - index % 6)) & 1)
                used += 1
                if used == 6:
                    out.append(value + 63)
                    value = used = 0
        if used:
            out.append((value << (6 - used)) + 63)
        return out.decode('ascii')
