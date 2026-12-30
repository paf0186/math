#!/bin/bash
# Hexagon API helper. Reads the credential header from a file outside the
# repository and never prints it. Responses go to NAME.json in the current
# directory; only the HTTP status is printed.
API=https://hexagonmath.org/api/v1
HDR=${HEXAGON_AUTH_HDR:-/home/paf/.config/hexagon/auth.hdr}
# hx METHOD PATH NAME [curl args...]
hx() {
	local m=$1 p=$2 o=$3; shift 3
	curl -sS -X "$m" -H @"$HDR" -A "hexagon-submit/1.0 (curl)" \
		-o "$o.json" -w "%{http_code}" "$@" "$API$p"
	echo " -> $o.json"
}
